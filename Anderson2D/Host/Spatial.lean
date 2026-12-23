module

public import Anderson2D.Host.Compare
public import Anderson2D.Host.Form
public import Anderson2D.Evol.Reference

/-!
# Response data of a field and the spatial bounds

The response data of a field in the units of Section 17, rectangles and weighted matrices,
the spatial bounds (17.2), and the one-torus facts for their transfer to the host: the bound
`β ≤ 4`, the Markov property, the moments, the mass bounds, the global mixed bound and a
cyclically ordered comparable grid.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Host

section SpatialFile

variable {l : ℕ} [NeZero l]

/-- The response data `(K, β, G(ν), ν)` of a field `ν` in the units of Section 17:
`c_x = βy_x²/K`, `C = diag(√(βy)) G diag(√(βy))`, `ℓ = (K/β)^{1/2}`. -/
def resp (K β : ℝ) (H : Matrix (Site l) (Site l) ℂ) (ν : Site l → ℂ) : RespData l :=
  ⟨K, β, green H β ν, ν⟩

/-- The sites of the rectangle `[s₁, s₁ + w₁) × [s₂, s₂ + w₂)`. -/
def rect (s : Site l) (w₁ w₂ : ℕ) : Finset (Site l) :=
  Finset.univ.filter fun x => (x.1 - s.1).val < w₁ ∧ (x.2 - s.2).val < w₂

/-- `d(x, S)`, the distance from a site to a set of sites (`0` for the empty set). -/
def setDist (S : Finset (Site l)) (x : Site l) : ℝ :=
  sInf ((fun y => (torusDist x y : ℝ)) '' (S : Set (Site l)))

/-- `diag((1 + ρ_{·S})^v) S₀ 1_S` with `ρ_{xS} = d(x, S)/ℓ` and `ℓ = h^{−1/2}`, as in
(17.2). -/
def weighted (d : RespData l) (v : ℕ) (S : Finset (Site l)) (S₀ : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  diagonal (fun x => (((1 + setDist S x * Real.sqrt d.h) ^ v : ℝ) : ℂ)) * S₀ *
    diagonal (fun x => if x ∈ S then (1 : ℂ) else 0)

/-- (17.2) for the orders `𝔅`, `𝔙` with constants `Cb`, `Cv`: `J_b ≤ C_b`,
`‖C‖_mix ≤ C_v` and the weighted mixed bound for both orientations `C`, `C*` and every rectangle
of sides at most `ℓ`. -/
def SpatialBounds (d : RespData l) (𝔅 𝔙 : Finset ℕ) (Cb Cv : ℕ → ℝ) : Prop :=
  (∀ b ∈ 𝔅, d.J b ≤ Cb b) ∧
    ∀ v ∈ 𝔙, MixLe d.mass d.C (Cv v) ∧
      ∀ (s : Site l) (w₁ w₂ : ℕ), 1 ≤ w₁ → 1 ≤ w₂ → (w₁ : ℝ) * Real.sqrt d.h ≤ 1 →
        (w₂ : ℝ) * Real.sqrt d.h ≤ 1 →
        MixLe d.mass (weighted d v (rect s w₁ w₂) d.C) (Cv v) ∧
          MixLe d.mass (weighted d v (rect s w₁ w₂) d.Cᴴ) (Cv v)

/-! ### The cyclic subdivision of `ℤ/l` -/

/-- The number `max(⌊l/p⌋, 1)` of arcs of the subdivision of `ℤ/l` into consecutive arcs of
length at least `p` (Section 17.1). -/
def spatial_arcCount (l p : ℕ) : ℕ := max (l / p) 1

/-- The first point `ip` of the `i`-th arc of the subdivision of `ℤ/l` (Section 17.1). -/
def spatial_arcStart (l p i : ℕ) : ZMod l := ((i * p : ℕ) : ZMod l)

/-- The length of the `i`-th arc: `p`, except for the last arc, which runs up to `l`
(Section 17.1). -/
def spatial_arcLen (l p i : ℕ) : ℕ :=
  if i + 1 < spatial_arcCount l p then p else l - (spatial_arcCount l p - 1) * p

/-- The arc of `t` in the subdivision of `ℤ/l` into the consecutive arcs `[ip, (i + 1)p)`, the last
arc running up to `l` (Section 17.1). -/
def spatial_arc (l p : ℕ) [NeZero l] (t : ZMod l) : Fin (spatial_arcCount l p) :=
  ⟨min (t.val / p) (spatial_arcCount l p - 1), by
    have : 1 ≤ spatial_arcCount l p := le_max_right _ _
    omega⟩

/-- `(t − a).val` is `t.val − a.val` or `l + t.val − a.val`. -/
private theorem spatial_val_sub (t a : ZMod l) :
    (a.val ≤ t.val ∧ (t - a).val + a.val = t.val) ∨
      (t.val < a.val ∧ (t - a).val + a.val = t.val + l) := by
  have h := ZMod.val_add (t - a) a
  rw [sub_add_cancel] at h
  have h1 := ZMod.val_lt (t - a)
  have h2 := ZMod.val_lt a
  have h3 := ZMod.val_lt t
  rcases Nat.lt_or_ge ((t - a).val + a.val) l with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h
    left
    omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
    right
    omega

omit [NeZero l] in
/-- `(i − j).val` on `Fin k` is `i.val − j.val` or `k + i.val − j.val`. -/
private theorem spatial_fin_sub {k : ℕ} (i j : Fin k) :
    (j.val ≤ i.val ∧ (i - j).val + j.val = i.val) ∨
      (i.val < j.val ∧ (i - j).val + j.val = i.val + k) := by
  rcases le_or_gt j i with h | h
  · left
    have e := Fin.coe_sub_iff_le.2 h
    have : j.val ≤ i.val := h
    omega
  · right
    have e := Fin.coe_sub_iff_lt.2 h
    have : i.val < j.val := h
    have := i.isLt
    omega

omit [NeZero l] in
/-- The counting facts of the subdivision: `(k − 1)p < l < kp + p`, and `kp ≤ l` for `k ≥ 2`. -/
private theorem spatial_arcCount_facts {p : ℕ} (hp : 0 < p) (hl : 0 < l) :
    1 ≤ spatial_arcCount l p ∧ (spatial_arcCount l p - 1) * p < l ∧
      l < spatial_arcCount l p * p + p ∧ (2 ≤ spatial_arcCount l p → spatial_arcCount l p * p ≤ l) ∧
      (spatial_arcCount l p = 1 → l < 2 * p) := by
  have h1 := Nat.lt_div_mul_add (a := l) hp
  have h2 := Nat.div_mul_le_self l p
  unfold spatial_arcCount
  rcases Nat.lt_or_ge (l / p) 1 with h | h
  · have e : l / p = 0 := Nat.lt_one_iff.mp h
    rw [e] at h1 ⊢
    have m : max 0 1 = 1 := rfl
    rw [m]
    refine ⟨le_rfl, by omega, by omega, fun h' => absurd h' (by omega), fun _ => by omega⟩
  · rw [max_eq_left h]
    have e : (l / p - 1) * p + p = l / p * p := by
      rw [Nat.sub_mul, one_mul]
      have : p ≤ l / p * p := by
        calc p = 1 * p := (one_mul p).symm
          _ ≤ l / p * p := Nat.mul_le_mul_right p h
      omega
    refine ⟨h, by omega, h1, fun _ => h2, fun h' => ?_⟩
    rw [h'] at h1
    omega

/-- The `i`-th arc: `t` lies in it exactly when `(t − ip).val` is less than its length. -/
private theorem spatial_arc_mem {p : ℕ} (hp : 0 < p) {i : ℕ} (hi : i < spatial_arcCount l p)
    (t : ZMod l) :
    (spatial_arc l p t).val = i ↔ (t - spatial_arcStart l p i).val < spatial_arcLen l p i := by
  obtain ⟨hk1, hk2, hk3, hk4, -⟩ := spatial_arcCount_facts (l := l) hp (NeZero.pos l)
  have hip : i * p ≤ (spatial_arcCount l p - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hval : (spatial_arcStart l p i).val = i * p := by
    unfold spatial_arcStart
    exact ZMod.val_cast_of_lt (by omega)
  have hu := ZMod.val_lt t
  have hdi : i ≤ t.val / p ↔ i * p ≤ t.val := Nat.le_div_iff_mul_le hp
  have hdi' : t.val / p < i + 1 ↔ t.val < (i + 1) * p := Nat.div_lt_iff_lt_mul hp
  have hdk : spatial_arcCount l p - 1 ≤ t.val / p ↔ (spatial_arcCount l p - 1) * p ≤ t.val :=
    Nat.le_div_iff_mul_le hp
  rw [add_one_mul] at hdi'
  have hnext : i + 1 < spatial_arcCount l p → i * p + p ≤ (spatial_arcCount l p - 1) * p :=
    fun h => by
      rw [← add_one_mul]
      exact Nat.mul_le_mul_right p (by omega)
  have hs := spatial_val_sub t (spatial_arcStart l p i)
  rw [hval] at hs
  simp only [spatial_arc, spatial_arcLen]
  have hlastB : ¬i + 1 < spatial_arcCount l p → i * p = (spatial_arcCount l p - 1) * p :=
    fun h => by
      congr 1
      omega
  generalize (spatial_arcCount l p - 1) * p = B at *
  split_ifs with hlast <;> omega

/-- The arcs advance by `0` or `1` (mod `k`) along `ℤ/l`. -/
private theorem spatial_arc_ord {p : ℕ} (hp : 0 < p) (t : ZMod l) :
    (spatial_arc l p (t + 1)).val = (spatial_arc l p t).val ∨
      (spatial_arc l p (t + 1)).val = ((spatial_arc l p t).val + 1) % spatial_arcCount l p := by
  obtain ⟨hk1, hk2, hk3, hk4, -⟩ := spatial_arcCount_facts (l := l) hp (NeZero.pos l)
  set k := spatial_arcCount l p with hk
  have hu := ZMod.val_lt t
  have h1 : (t + 1).val = (t.val + 1) % l := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  simp only [spatial_arc]
  rw [h1]
  rcases Nat.lt_or_ge (t.val + 1) l with h | h
  · rw [Nat.mod_eq_of_lt h]
    have a1 := Nat.lt_div_mul_add (a := t.val) hp
    have a2 := Nat.div_mul_le_self t.val p
    have b1 := Nat.lt_div_mul_add (a := t.val + 1) hp
    have b2 := Nat.div_mul_le_self (t.val + 1) p
    have c1 : t.val / p ≤ (t.val + 1) / p := Nat.div_le_div_right (by omega)
    have c2 : (t.val + 1) / p ≤ t.val / p + 1 := by
      have : (t.val + 1) / p < t.val / p + 1 + 1 := by
        rw [Nat.div_lt_iff_lt_mul hp, add_one_mul, add_one_mul]
        omega
      omega
    rcases Nat.lt_or_ge (t.val / p) (k - 1) with h' | h'
    · rcases Nat.eq_or_lt_of_le c1 with e | e
      · left
        rw [← e]
      · right
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · left
      omega
  · have e : t.val + 1 = l := by omega
    rw [e, Nat.mod_self, Nat.zero_div]
    have hk' : k - 1 ≤ t.val / p := by
      rw [Nat.le_div_iff_mul_le hp]
      rcases Nat.lt_or_ge k 2 with h2 | h2
      · have : k - 1 = 0 := by omega
        rw [this, zero_mul]
        exact Nat.zero_le _
      · have := hk4 h2
        have : (k - 1) * p + p = k * p := by
          rw [← add_one_mul]
          congr 1
          omega
        omega
    right
    rw [min_eq_right hk', Nat.sub_add_cancel hk1, Nat.mod_self]
    simp

/-- The lengths of the arcs: `1 ≤ len ≤ min(l, 2p − 1)`, and `p ≤ len` unless the arc is the
whole circle. -/
private theorem spatial_arcLen_bounds {p : ℕ} (hp : 0 < p) {i : ℕ} (hi : i < spatial_arcCount l p) :
    0 < spatial_arcLen l p i ∧ spatial_arcLen l p i ≤ l ∧ spatial_arcLen l p i + 1 ≤ 2 * p ∧
      (p ≤ spatial_arcLen l p i ∨ spatial_arcLen l p i = l) := by
  obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := spatial_arcCount_facts (l := l) hp (NeZero.pos l)
  have hl := NeZero.pos l
  unfold spatial_arcLen
  split_ifs with h
  · have := hk4 (by omega)
    have : 2 * p ≤ spatial_arcCount l p * p := Nat.mul_le_mul_right p (by omega)
    omega
  · rcases Nat.lt_or_ge (spatial_arcCount l p) 2 with h2 | h2
    · have e : spatial_arcCount l p = 1 := by omega
      have := hk5 e
      have e' : (spatial_arcCount l p - 1) * p = 0 := by rw [e]; simp
      rw [e']
      omega
    · have := hk4 h2
      have : (spatial_arcCount l p - 1) * p + p = spatial_arcCount l p * p := by
        rw [← add_one_mul]
        congr 1
        omega
      omega

/-! ### Mixed norms on a partition into cells -/

/-- The fourth power of `‖u‖_{4,c}` is `Σ c⁻¹ |u|⁴`. -/
private theorem spatial_wNorm4_pow (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖u a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖u‖_{4,c} ≥ 0`. -/
private theorem spatial_wNorm4_nonneg (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    0 ≤ wNorm 4 c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The fourth power of `‖x‖_{4/3,c}` is the cube of `Σ c^{1/3} |x|^{4/3}`. -/
private theorem spatial_wNorm43_pow (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (x : Site l → ℂ) :
    wNorm (4 / 3) c x ^ 4 = (∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ 3 := by
  have hS : 0 ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖x a‖ ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num, show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul hS, ← Real.rpow_natCast]
  norm_num

/-- `‖x‖_{4/3,c} ≥ 0`. -/
private theorem spatial_wNorm43_nonneg (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (x : Site l → ℂ) :
    0 ≤ wNorm (4 / 3) c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `Σ aᵢ³ ≤ (Σ aᵢ)³` for nonnegative `aᵢ`. -/
private theorem spatial_sum_cube_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 3 ≤ (∑ i ∈ s, f i) ^ 3 := by
  have hS : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  calc ∑ i ∈ s, f i ^ 3 ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ 2 := Finset.sum_le_sum fun i hi => by
        have h1 : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum hf hi
        have h0 := hf i hi
        have : f i ^ 2 ≤ (∑ j ∈ s, f j) ^ 2 := pow_le_pow_left₀ h0 h1 2
        nlinarith
    _ = (∑ i ∈ s, f i) ^ 3 := by rw [← Finset.sum_mul]; ring

/-- Weighted Hölder: `(Σ αᵢ bᵢ)⁴ ≤ (Σ αᵢ)³ Σ αᵢ bᵢ⁴` for `αᵢ ≥ 0`. -/
private theorem spatial_holder4 {ι : Type*} (s : Finset ι) (α b : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) :
    (∑ i ∈ s, α i * b i) ^ 4 ≤ (∑ i ∈ s, α i) ^ 3 * ∑ i ∈ s, α i * b i ^ 4 := by
  have h1 : (∑ i ∈ s, α i * b i) ^ 2 ≤ (∑ i ∈ s, α i) * ∑ i ∈ s, α i * b i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hα
      (fun i hi => mul_nonneg (hα i hi) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  have h2 : (∑ i ∈ s, α i * b i ^ 2) ^ 2 ≤ (∑ i ∈ s, α i) * ∑ i ∈ s, α i * b i ^ 4 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hα
      (fun i hi => mul_nonneg (hα i hi) (by positivity)) fun i _ => le_of_eq (by ring)
  have hA : 0 ≤ ∑ i ∈ s, α i := Finset.sum_nonneg hα
  have hB : 0 ≤ ∑ i ∈ s, α i * b i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hα i hi) (sq_nonneg _)
  have h0 : 0 ≤ (∑ i ∈ s, α i * b i) ^ 2 := sq_nonneg _
  calc (∑ i ∈ s, α i * b i) ^ 4 = ((∑ i ∈ s, α i * b i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, α i) * ∑ i ∈ s, α i * b i ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (∑ i ∈ s, α i) ^ 2 * (∑ i ∈ s, α i * b i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, α i) ^ 2 * ((∑ i ∈ s, α i) * ∑ i ∈ s, α i * b i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (∑ i ∈ s, α i) ^ 3 * ∑ i ∈ s, α i * b i ^ 4 := by ring

/-- The global mixed bound from bounds on the cells of a partition: if the sites are partitioned
into cells `R I`, every cell has `‖diag(w_I) C 1_{R I}‖_mix ≤ W` with weights `w_I ≥ 1`, and
`Σ_I w_I(z)⁻¹ ≤ A` at every site, then `‖C‖_mix ≤ A W`. -/
private theorem spatial_mix_of_cover {ι : Type*} [Fintype ι] (c : Site l → ℝ)
    (hc : ∀ x, 0 < c x) (C : Matrix (Site l) (Site l) ℂ) (R : ι → Finset (Site l))
    (cellOf : Site l → ι) (hR : ∀ I y, y ∈ R I ↔ cellOf y = I) (wt : ι → Site l → ℝ)
    (hwt : ∀ I z, 1 ≤ wt I z) (A W : ℝ) (hA1 : 1 ≤ A) (hW0 : 0 ≤ W)
    (hA : ∀ z, ∑ I, 1 / wt I z ≤ A)
    (hW : ∀ I, MixLe c (diagonal (fun z => ((wt I z : ℝ) : ℂ)) * C *
      diagonal (fun y => if y ∈ R I then (1 : ℂ) else 0)) W) :
    MixLe c C (A * W) := by
  intro x
  classical
  set xI : ι → Site l → ℂ := fun I y => if cellOf y = I then x y else 0 with hxI
  set u : ι → Site l → ℂ := fun I => (diagonal (fun z => ((wt I z : ℝ) : ℂ)) * C *
      diagonal (fun y => if y ∈ R I then (1 : ℂ) else 0)) *ᵥ xI I with hu
  have hwpos : ∀ I z, 0 < wt I z := fun I z => lt_of_lt_of_le one_pos (hwt I z)
  -- the decomposition of `x` and of `Cx` over the cells
  have hxsum : x = ∑ I, xI I := by
    funext y
    rw [Finset.sum_apply]
    simp only [hxI]
    rw [Finset.sum_ite_eq]
    simp
  have hCx : ∀ z, (C *ᵥ x) z = ∑ I, (C *ᵥ xI I) z := fun z => by
    conv_lhs => rw [hxsum]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
  have hind : ∀ I, diagonal (fun y => if y ∈ R I then (1 : ℂ) else 0) *ᵥ xI I = xI I :=
    fun I => by
      funext y
      rw [Matrix.mulVec_diagonal]
      simp only [hxI, hR]
      split_ifs <;> simp
  have hu' : ∀ I z, u I z = ((wt I z : ℝ) : ℂ) * (C *ᵥ xI I) z := fun I z => by
    simp only [hu]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hind, Matrix.mulVec_diagonal]
  have hnorm : ∀ I z, ‖(C *ᵥ xI I) z‖ = 1 / wt I z * ‖u I z‖ := fun I z => by
    rw [hu', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hwpos I z)]
    field_simp [(hwpos I z).ne']
  -- the pointwise bound `|(Cx)_z|⁴ ≤ A³ Σ_I |u_I(z)|⁴`
  have hpt : ∀ z, ‖(C *ᵥ x) z‖ ^ 4 ≤ A ^ 3 * ∑ I, ‖u I z‖ ^ 4 := fun z => by
    have h1 : ‖(C *ᵥ x) z‖ ≤ ∑ I, 1 / wt I z * ‖u I z‖ := by
      rw [hCx]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun I _ => hnorm I z
    have hα : ∀ I ∈ (Finset.univ : Finset ι), 0 ≤ 1 / wt I z := fun I _ =>
      (one_div_pos.2 (hwpos I z)).le
    have h2 := spatial_holder4 Finset.univ (fun I => 1 / wt I z) (fun I => ‖u I z‖) hα
    have h3 : ∑ I, 1 / wt I z * ‖u I z‖ ^ 4 ≤ ∑ I, ‖u I z‖ ^ 4 :=
      Finset.sum_le_sum fun I _ => by
        have : 1 / wt I z ≤ 1 := by
          rw [div_le_one (hwpos I z)]
          exact hwt I z
        nlinarith [pow_nonneg (norm_nonneg (u I z)) 4]
    have hS0 : 0 ≤ ∑ I, 1 / wt I z := Finset.sum_nonneg hα
    have h4 : (∑ I, 1 / wt I z) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hS0 (hA z) 3
    have h5 : 0 ≤ ∑ I, ‖u I z‖ ^ 4 := Finset.sum_nonneg fun I _ => by positivity
    have h6 : 0 ≤ ∑ I, 1 / wt I z * ‖u I z‖ ^ 4 :=
      Finset.sum_nonneg fun I _ => mul_nonneg (hα I (Finset.mem_univ _)) (by positivity)
    calc ‖(C *ᵥ x) z‖ ^ 4 ≤ (∑ I, 1 / wt I z * ‖u I z‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 4
      _ ≤ (∑ I, 1 / wt I z) ^ 3 * ∑ I, 1 / wt I z * ‖u I z‖ ^ 4 := h2
      _ ≤ A ^ 3 * ∑ I, ‖u I z‖ ^ 4 :=
          mul_le_mul h4 h3 h6 (by positivity)
  -- the cell bounds in fourth powers
  set N43 : Site l → ℂ → ℝ := fun a v => c a ^ (1 / 3 : ℝ) * ‖v‖ ^ (4 / 3 : ℝ) with hN43
  have hN43nn : ∀ a v, 0 ≤ N43 a v := fun a v =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hcell : ∀ I, ∑ z, (c z)⁻¹ * ‖u I z‖ ^ 4 ≤ W ^ 4 * (∑ a, N43 a (xI I a)) ^ 3 := fun I => by
    have h := hW I (xI I)
    have h0 := spatial_wNorm4_nonneg c hc (u I)
    have h4 := pow_le_pow_left₀ h0 h 4
    rw [spatial_wNorm4_pow c hc, mul_pow, spatial_wNorm43_pow c hc] at h4
    exact h4
  -- the sum over the cells of the `4/3`-masses is that of `x`
  have hsplit : ∑ I, ∑ a, N43 a (xI I a) = ∑ a, N43 a (x a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : ∀ I, N43 a (xI I a) = if cellOf a = I then N43 a (x a) else 0 := fun I => by
      simp only [hxI]
      split_ifs
      · rfl
      · simp [hN43, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    simp only [this]
    rw [Finset.sum_ite_eq]
    simp
  have hcube : ∑ I, (∑ a, N43 a (xI I a)) ^ 3 ≤ (∑ a, N43 a (x a)) ^ 3 := by
    rw [← hsplit]
    exact spatial_sum_cube_le _ _ fun I _ => Finset.sum_nonneg fun a _ => hN43nn _ _
  -- assembling
  have hfin : wNorm 4 c (C *ᵥ x) ^ 4 ≤ (A * W * wNorm (4 / 3) c x) ^ 4 := by
    rw [spatial_wNorm4_pow c hc, mul_pow, spatial_wNorm43_pow c hc]
    have hcz : ∀ z, 0 ≤ (c z)⁻¹ := fun z => inv_nonneg.2 (hc z).le
    calc ∑ z, (c z)⁻¹ * ‖(C *ᵥ x) z‖ ^ 4 ≤ ∑ z, (c z)⁻¹ * (A ^ 3 * ∑ I, ‖u I z‖ ^ 4) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hcz z)
      _ = A ^ 3 * ∑ I, ∑ z, (c z)⁻¹ * ‖u I z‖ ^ 4 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ A ^ 3 * ∑ I, W ^ 4 * (∑ a, N43 a (xI I a)) ^ 3 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => hcell I) (by positivity)
      _ = A ^ 3 * W ^ 4 * ∑ I, (∑ a, N43 a (xI I a)) ^ 3 := by rw [← Finset.mul_sum]; ring
      _ ≤ A ^ 3 * W ^ 4 * (∑ a, N43 a (x a)) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ (A * W) ^ 4 * (∑ a, N43 a (x a)) ^ 3 := by
          have hS : 0 ≤ (∑ a, N43 a (x a)) ^ 3 :=
            pow_nonneg (Finset.sum_nonneg fun a _ => hN43nn _ _) 3
          have : A ^ 3 * W ^ 4 ≤ (A * W) ^ 4 := by
            rw [mul_pow]
            have hW4 : 0 ≤ W ^ 4 := by positivity
            have : A ^ 3 ≤ A ^ 4 := pow_le_pow_right₀ hA1 (by norm_num)
            nlinarith
          exact mul_le_mul_of_nonneg_right this hS
  exact (pow_le_pow_iff_left₀ (spatial_wNorm4_nonneg c hc _)
    (mul_nonneg (mul_nonneg (by linarith) hW0) (spatial_wNorm43_nonneg c hc x))
    (by norm_num)).1 hfin

/-! ### The weights on the grid -/

/-- `F(g)`: the weight `1` at grid distance `0` and `27/(g + 2)³` at grid distance `g ≥ 1`. -/
def spatial_wt (g : ℕ) : ℝ := if g = 0 then 1 else 27 / ((g : ℝ) + 2) ^ 3

private theorem spatial_wt_nonneg (g : ℕ) : 0 ≤ spatial_wt g := by
  unfold spatial_wt
  split_ifs <;> positivity

/-- `Σ_{a, b < n} F(max(a, b)) ≤ 28 − 54/(n + 1)` for `n ≥ 1`. -/
private theorem spatial_sumF_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, spatial_wt (max a b) ≤ 28 - 54 / ((n : ℝ) + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [spatial_wt]
  | succ n hn ih =>
    have hstep : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), spatial_wt (max a b) =
        (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, spatial_wt (max a b)) +
          (2 * n + 1) * spatial_wt n := by
      rw [Finset.sum_range_succ]
      have e1 : ∀ a ∈ Finset.range n, ∑ b ∈ Finset.range (n + 1), spatial_wt (max a b) =
          (∑ b ∈ Finset.range n, spatial_wt (max a b)) + spatial_wt n := fun a ha => by
        rw [Finset.sum_range_succ, max_eq_right (Finset.mem_range.1 ha).le]
      have e2 : ∑ b ∈ Finset.range (n + 1), spatial_wt (max n b) = (n + 1) * spatial_wt n := by
        rw [Finset.sum_congr rfl fun b hb =>
          congrArg spatial_wt (max_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, e2]
      ring
    rw [hstep]
    have hF : spatial_wt n = 27 / ((n : ℝ) + 2) ^ 3 := by
      unfold spatial_wt
      split_ifs with h0
      · omega
      · rfl
    rw [hF]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have key : (2 * (n : ℝ) + 1) * (27 / ((n : ℝ) + 2) ^ 3) ≤
        54 / ((n : ℝ) + 1) - 54 / ((n + 1 : ℕ) + 1 : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf
      have hn0 : (0 : ℝ) < n := by linarith
      nlinarith [sq_nonneg (n : ℝ), mul_pos hn0 hn0]
    linarith

/-- `Σ_{a, b < n} F(max(a, b)) ≤ 28`. -/
private theorem spatial_sumF_le' (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, spatial_wt (max a b) ≤ 28 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    norm_num
  · have := spatial_sumF_le n h
    have : 0 ≤ 54 / ((n : ℝ) + 1) := by positivity
    linarith

/-- The sum of `F` of the cyclic Chebyshev distance over a `k × k` grid of labels is at most
`4 · 28 = 112`. -/
private theorem spatial_sumF_grid {k : ℕ} [NeZero k] (i₀ j₀ : Fin k) :
    ∑ I : Fin k × Fin k, spatial_wt (max (finDist I.1 i₀) (finDist I.2 j₀)) ≤ 112 := by
  have hpt : ∀ I : Fin k × Fin k, spatial_wt (max (finDist I.1 i₀) (finDist I.2 j₀)) ≤
      spatial_wt (max (I.1 - i₀).val (I.2 - j₀).val) +
        spatial_wt (max (I.1 - i₀).val (j₀ - I.2).val) +
        spatial_wt (max (i₀ - I.1).val (I.2 - j₀).val) +
        spatial_wt (max (i₀ - I.1).val (j₀ - I.2).val) := fun I => by
    have h1 := spatial_wt_nonneg (max (I.1 - i₀).val (I.2 - j₀).val)
    have h2 := spatial_wt_nonneg (max (I.1 - i₀).val (j₀ - I.2).val)
    have h3 := spatial_wt_nonneg (max (i₀ - I.1).val (I.2 - j₀).val)
    have h4 := spatial_wt_nonneg (max (i₀ - I.1).val (j₀ - I.2).val)
    unfold finDist
    rcases min_choice (I.1 - i₀).val (i₀ - I.1).val with e | e <;>
      rcases min_choice (I.2 - j₀).val (j₀ - I.2).val with f | f <;>
      rw [e, f] <;> linarith
  have hre : ∀ (σ τ : Fin k → Fin k), Function.Bijective σ → Function.Bijective τ →
      ∑ I : Fin k × Fin k, spatial_wt (max (σ I.1).val (τ I.2).val) ≤ 28 := by
    intro σ τ hσ hτ
    rw [Fintype.sum_prod_type]
    have e : ∑ x : Fin k, ∑ y : Fin k, spatial_wt (max (σ x).val (τ y).val) =
        ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k, spatial_wt (max a b) := by
      rw [Function.Bijective.sum_comp hσ (fun a => ∑ y : Fin k, spatial_wt (max a.val (τ y).val))]
      rw [Fin.sum_univ_eq_sum_range (fun a => ∑ y : Fin k, spatial_wt (max a (τ y).val))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Function.Bijective.sum_comp hτ (fun b => spatial_wt (max a b.val))]
      exact Fin.sum_univ_eq_sum_range (fun b => spatial_wt (max a b)) k
    rw [e]
    exact spatial_sumF_le' k
  have b1 : Function.Bijective (fun x : Fin k => x - i₀) := (Equiv.subRight i₀).bijective
  have b2 : Function.Bijective (fun x : Fin k => i₀ - x) := (Equiv.subLeft i₀).bijective
  have c1 : Function.Bijective (fun x : Fin k => x - j₀) := (Equiv.subRight j₀).bijective
  have c2 : Function.Bijective (fun x : Fin k => j₀ - x) := (Equiv.subLeft j₀).bijective
  have s1 := hre _ _ b1 c1
  have s2 := hre _ _ b1 c2
  have s3 := hre _ _ b2 c1
  have s4 := hre _ _ b2 c2
  calc _ ≤ ∑ I : Fin k × Fin k, (spatial_wt (max (I.1 - i₀).val (I.2 - j₀).val) +
        spatial_wt (max (I.1 - i₀).val (j₀ - I.2).val) +
        spatial_wt (max (i₀ - I.1).val (I.2 - j₀).val) +
        spatial_wt (max (i₀ - I.1).val (j₀ - I.2).val)) := Finset.sum_le_sum fun I _ => hpt I
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 112 := by linarith

/-! ### Distances between cells of the subdivision -/

/-- A label `i` of `Fin k` has cyclic distance `0` to itself. -/
private theorem spatial_finDist_self {k : ℕ} (i : Fin k) : finDist i i = 0 := by
  have h : (i - i).val = i.val - i.val := Fin.coe_sub_iff_le.2 le_rfl
  simp [finDist, h]

/-- Two points of `ℤ/l` in different arcs are at least `(D − 1)p + 1` apart along the forward
direction, where `D` is the forward label difference. -/
private theorem spatial_arc_gap {p : ℕ} (hp : 0 < p) (t y : ZMod l)
    (hne : spatial_arc l p y ≠ spatial_arc l p t) :
    (spatial_arc l p y - spatial_arc l p t).val * p + 1 ≤ (y - t).val + p := by
  obtain ⟨hk1, hk2, hk3, hk4, -⟩ := spatial_arcCount_facts (l := l) hp (NeZero.pos l)
  have hne' : (spatial_arc l p y).val ≠ (spatial_arc l p t).val := fun h => hne (Fin.ext h)
  have hat0 : (spatial_arc l p t).val = min (t.val / p) (spatial_arcCount l p - 1) := rfl
  have hby0 : (spatial_arc l p y).val = min (y.val / p) (spatial_arcCount l p - 1) := rfl
  have hak := (spatial_arc l p t).isLt
  have hbk := (spatial_arc l p y).isLt
  have hat : (spatial_arc l p t).val * p ≤ t.val :=
    (Nat.le_div_iff_mul_le hp).1 (hat0 ▸ min_le_left _ _)
  have hby : (spatial_arc l p y).val * p ≤ y.val :=
    (Nat.le_div_iff_mul_le hp).1 (hby0 ▸ min_le_left _ _)
  have hat' : (spatial_arc l p t).val + 1 < spatial_arcCount l p →
      t.val < (spatial_arc l p t).val * p + p := fun h => by
    have e : (spatial_arc l p t).val = t.val / p := by omega
    rw [e]
    exact Nat.lt_div_mul_add hp
  have hlast : (spatial_arc l p t).val + 1 = spatial_arcCount l p →
      (spatial_arc l p t).val * p + p = spatial_arcCount l p * p := fun h => by
    have e : spatial_arcCount l p * p = ((spatial_arc l p t).val + 1) * p := by rw [h]
    rw [e, add_one_mul]
  have hmono : t.val ≤ y.val → (spatial_arc l p t).val ≤ (spatial_arc l p y).val := fun h => by
    rw [hat0, hby0]
    exact min_le_min_right _ (Nat.div_le_div_right h)
  have hmono' : y.val ≤ t.val → (spatial_arc l p y).val ≤ (spatial_arc l p t).val := fun h => by
    rw [hat0, hby0]
    exact min_le_min_right _ (Nat.div_le_div_right h)
  have hu := ZMod.val_lt t
  have hv := ZMod.val_lt y
  have hz := spatial_val_sub y t
  have hfin : ((spatial_arc l p t).val ≤ (spatial_arc l p y).val ∧
        (spatial_arc l p y - spatial_arc l p t).val * p + (spatial_arc l p t).val * p =
          (spatial_arc l p y).val * p) ∨
      ((spatial_arc l p y).val < (spatial_arc l p t).val ∧
        (spatial_arc l p y - spatial_arc l p t).val * p + (spatial_arc l p t).val * p =
          (spatial_arc l p y).val * p + spatial_arcCount l p * p) := by
    rcases spatial_fin_sub (spatial_arc l p y) (spatial_arc l p t) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [← add_mul, h2]⟩
    · exact Or.inr ⟨h1, by rw [← add_mul, h2, add_mul]⟩
  have hk2' : (spatial_arc l p y).val < (spatial_arc l p t).val →
      spatial_arcCount l p * p ≤ l := fun h => hk4 (by omega)
  generalize (spatial_arc l p y - spatial_arc l p t).val * p = Dp at *
  generalize (spatial_arc l p t).val * p = Ap at *
  generalize (spatial_arc l p y).val * p = Bp at *
  generalize spatial_arcCount l p * p = Kp at *
  rcases Nat.lt_or_ge ((spatial_arc l p t).val + 1) (spatial_arcCount l p) with h | h
  · have := hat' h
    omega
  · have := hlast (by omega)
    omega

/-- Points of `ℤ/l` in arcs at cyclic label distance `g ≥ 1` are at cyclic distance at least
`(g − 1)p + 1`. -/
private theorem spatial_arc_cyclicDist {p : ℕ} (hp : 0 < p) (t y : ZMod l)
    (hne : spatial_arc l p y ≠ spatial_arc l p t) :
    finDist (spatial_arc l p y) (spatial_arc l p t) * p + 1 ≤ cyclicDist t y + p := by
  have g1 := spatial_arc_gap hp t y hne
  have g2 := spatial_arc_gap hp y t (Ne.symm hne)
  have m1 : finDist (spatial_arc l p y) (spatial_arc l p t) * p ≤
      (spatial_arc l p y - spatial_arc l p t).val * p :=
    Nat.mul_le_mul_right p (min_le_left _ _)
  have m2 : finDist (spatial_arc l p y) (spatial_arc l p t) * p ≤
      (spatial_arc l p t - spatial_arc l p y).val * p :=
    Nat.mul_le_mul_right p (min_le_right _ _)
  unfold cyclicDist
  omega

/-- The rectangle of the cell `I` of the product subdivision. -/
private theorem spatial_cell_mem {p : ℕ} (hp : 0 < p)
    (I : Fin (spatial_arcCount l p) × Fin (spatial_arcCount l p)) (y : Site l) :
    y ∈ rect (spatial_arcStart l p I.1.val, spatial_arcStart l p I.2.val)
        (spatial_arcLen l p I.1.val) (spatial_arcLen l p I.2.val) ↔
      (spatial_arc l p y.1, spatial_arc l p y.2) = I := by
  simp only [rect, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, Fin.ext_iff,
    spatial_arc_mem hp I.1.isLt, spatial_arc_mem hp I.2.isLt]

omit [NeZero l] in
/-- `setDist S z ≥ 0`. -/
private theorem spatial_setDist_nonneg (S : Finset (Site l)) (z : Site l) : 0 ≤ setDist S z :=
  Real.sInf_nonneg (by
    rintro _ ⟨y, -, rfl⟩
    positivity)

omit [NeZero l] in
/-- A lower bound for `setDist S z` from a lower bound at every point of a nonempty `S`. -/
private theorem spatial_setDist_ge (S : Finset (Site l)) (z : Site l) (hS : S.Nonempty) (B : ℝ)
    (h : ∀ y ∈ S, B ≤ (torusDist z y : ℝ)) : B ≤ setDist S z := by
  unfold setDist
  obtain ⟨y₀, hy₀⟩ := hS
  refine le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

/-- The weight of the cell `I` at `z`: `(1 + d(z, I)/ℓ)³ ≥ 1`, and its inverse is at most
`F(g)`, `g` the cyclic Chebyshev label distance, when the arcs have length at least `ℓ/3`. -/
private theorem spatial_cell_weight {p : ℕ} (hp : 0 < p) {s : ℝ} (hs : 0 < s)
    (hps : 1 ≤ 3 * p * s) (I : Fin (spatial_arcCount l p) × Fin (spatial_arcCount l p))
    (z : Site l) :
    1 ≤ (1 + setDist (rect (spatial_arcStart l p I.1.val, spatial_arcStart l p I.2.val)
        (spatial_arcLen l p I.1.val) (spatial_arcLen l p I.2.val)) z * s) ^ 3 ∧
      1 / (1 + setDist (rect (spatial_arcStart l p I.1.val, spatial_arcStart l p I.2.val)
        (spatial_arcLen l p I.1.val) (spatial_arcLen l p I.2.val)) z * s) ^ 3 ≤
        spatial_wt (max (finDist I.1 (spatial_arc l p z.1))
          (finDist I.2 (spatial_arc l p z.2))) := by
  set S := rect (spatial_arcStart l p I.1.val, spatial_arcStart l p I.2.val)
    (spatial_arcLen l p I.1.val) (spatial_arcLen l p I.2.val) with hS
  have hD := spatial_setDist_nonneg S z
  have hw1 : 1 ≤ 1 + setDist S z * s := by nlinarith
  have hw : 1 ≤ (1 + setDist S z * s) ^ 3 := one_le_pow₀ hw1
  refine ⟨hw, ?_⟩
  set g := max (finDist I.1 (spatial_arc l p z.1)) (finDist I.2 (spatial_arc l p z.2)) with hg
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · rw [h0]
    simp only [spatial_wt, ite_true]
    rw [div_le_one (by linarith)]
    exact hw
  · have hF : spatial_wt g = 27 / ((g : ℝ) + 2) ^ 3 := by
      unfold spatial_wt
      split_ifs with h
      · omega
      · rfl
    rw [hF]
    -- the distance from `z` to the cell
    have hne : S.Nonempty := by
      refine ⟨(spatial_arcStart l p I.1.val, spatial_arcStart l p I.2.val), ?_⟩
      rw [hS, spatial_cell_mem hp]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · rw [spatial_arc_mem hp I.1.isLt, sub_self, ZMod.val_zero]
        exact (spatial_arcLen_bounds hp I.1.isLt).1
      · rw [spatial_arc_mem hp I.2.isLt, sub_self, ZMod.val_zero]
        exact (spatial_arcLen_bounds hp I.2.isLt).1
    have hdist : ((g * p + 1 : ℕ) : ℝ) - p ≤ setDist S z := by
      refine spatial_setDist_ge S z hne _ fun y hy => ?_
      rw [hS, spatial_cell_mem hp] at hy
      have hy1 : spatial_arc l p y.1 = I.1 := congrArg Prod.fst hy
      have hy2 : spatial_arc l p y.2 = I.2 := congrArg Prod.snd hy
      have key : g * p + 1 ≤ torusDist z y + p := by
        unfold torusDist
        rcases le_total (finDist I.2 (spatial_arc l p z.2)) (finDist I.1 (spatial_arc l p z.1))
          with h | h
        · have hgv : g = finDist I.1 (spatial_arc l p z.1) := by rw [hg]; exact max_eq_left h
          have hne1 : spatial_arc l p y.1 ≠ spatial_arc l p z.1 := by
            intro e
            rw [hy1] at e
            rw [hgv, e, spatial_finDist_self] at hpos
            exact absurd hpos (lt_irrefl 0)
          have := spatial_arc_cyclicDist hp z.1 y.1 hne1
          rw [hy1, ← hgv] at this
          omega
        · have hgv : g = finDist I.2 (spatial_arc l p z.2) := by rw [hg]; exact max_eq_right h
          have hne2 : spatial_arc l p y.2 ≠ spatial_arc l p z.2 := by
            intro e
            rw [hy2] at e
            rw [hgv, e, spatial_finDist_self] at hpos
            exact absurd hpos (lt_irrefl 0)
          have := spatial_arc_cyclicDist hp z.2 y.2 hne2
          rw [hy2, ← hgv] at this
          omega
      have : ((g * p + 1 : ℕ) : ℝ) ≤ ((torusDist z y + p : ℕ) : ℝ) := by exact_mod_cast key
      push_cast at this ⊢
      linarith
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hpos
    have hlow : ((g : ℝ) + 2) / 3 ≤ 1 + setDist S z * s := by
      push_cast at hdist
      have h1 : ((g : ℝ) * p + 1 - p) * s ≤ setDist S z * s :=
        mul_le_mul_of_nonneg_right hdist hs.le
      have h2 : ((g : ℝ) - 1) * (1 / 3) ≤ ((g : ℝ) - 1) * (p * s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have hpos3 : 0 < (((g : ℝ) + 2) / 3) ^ 3 := by positivity
    calc 1 / (1 + setDist S z * s) ^ 3 ≤ 1 / (((g : ℝ) + 2) / 3) ^ 3 :=
          one_div_le_one_div_of_le hpos3 (pow_le_pow_left₀ (by positivity) hlow 3)
      _ = 27 / ((g : ℝ) + 2) ^ 3 := by
          field_simp
          ring

/-- For `ℓ ≥ 1` and `p = ⌈ℓ/3⌉`: `ℓ/3 ≤ p`, and every length `n` with `n + 1 ≤ 2p` is at
most `ℓ`. -/
private theorem spatial_ceil_facts {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    0 < ⌈ℓ / 3⌉₊ ∧ ℓ / 3 ≤ (⌈ℓ / 3⌉₊ : ℝ) ∧
      ∀ n : ℕ, n + 1 ≤ 2 * ⌈ℓ / 3⌉₊ → (n : ℝ) ≤ ℓ := by
  have h0 : 0 < ℓ / 3 := by linarith
  have hp := Nat.ceil_pos.2 h0
  have hle := Nat.le_ceil (ℓ / 3)
  have hlt := Nat.ceil_lt_add_one h0.le
  refine ⟨hp, hle, fun n hn => ?_⟩
  have hn' : (n : ℝ) + 1 ≤ 2 * (⌈ℓ / 3⌉₊ : ℝ) := by exact_mod_cast hn
  rcases Nat.lt_or_ge ⌈ℓ / 3⌉₊ 2 with h | h
  · have e : ⌈ℓ / 3⌉₊ = 1 := by omega
    rw [e] at hn'
    push_cast at hn'
    linarith
  · have h2 : (2 : ℝ) ≤ ⌈ℓ / 3⌉₊ := by exact_mod_cast h
    linarith

/-! ### Counting sites -/

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem spatial_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- At most `2ρ + 1` points of `ℤ/l` lie within cyclic distance `ρ` of a point. -/
private theorem spatial_card_cyclic (a : ZMod l) (ρ : ℕ) :
    (Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ)).card ≤ 2 * ρ + 1 := by
  have hinj : Set.InjOn (fun c : ZMod l => (a - c).valMinAbs)
      (Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ) : Set (ZMod l)) := by
    intro c _ c' _ h
    have h1 := congrArg (fun k : ℤ => (k : ZMod l)) h
    simp only [ZMod.coe_valMinAbs] at h1
    simpa using h1
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : ZMod l => cyclicDist a c ≤ ρ),
      (a - c).valMinAbs ∈ Finset.Icc (-(ρ : ℤ)) ρ := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [spatial_cyclicDist_eq] at hc
    simp only [Finset.mem_Icc]
    omega
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at h
  omega

/-- At most `(2ρ + 1)²` sites lie within distance `ρ` of a site. -/
private theorem spatial_card_ball (x : Site l) (ρ : ℕ) :
    (Finset.univ.filter (fun z : Site l => torusDist x z ≤ ρ)).card ≤ (2 * ρ + 1) ^ 2 := by
  have hsub : Finset.univ.filter (fun z : Site l => torusDist x z ≤ ρ) ⊆
      (Finset.univ.filter (fun c : ZMod l => cyclicDist x.1 c ≤ ρ)) ×ˢ
        (Finset.univ.filter (fun c : ZMod l => cyclicDist x.2 c ≤ ρ)) := by
    intro z hz
    have hz' : torusDist x z ≤ ρ := (Finset.mem_filter.1 hz).2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(le_max_left _ _).trans hz', (le_max_right _ _).trans hz'⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (spatial_card_cyclic _ _) (spatial_card_cyclic _ _)

/-- A cyclic arc `{a, a + 1, …, a + n − 1}` with `n ≤ l` has `n` points. -/
private theorem spatial_card_arc (a : ZMod l) {n : ℕ} (hn : n ≤ l) :
    (Finset.univ.filter fun t : ZMod l => (t - a).val < n).card = n := by
  have e : (Finset.univ.filter fun t : ZMod l => (t - a).val < n) =
      (Finset.range n).image fun m : ℕ => a + (m : ZMod l) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(t - a).val, h, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    · rintro ⟨m, hm, rfl⟩
      rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
      exact hm
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro m hm m' hm' h
  have h' : (m : ZMod l) = m' := add_left_cancel h
  have := congrArg ZMod.val h'
  simp only [Finset.coe_range, Set.mem_Iio] at hm hm'
  rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this

/-- A cell of a grid comparable to `ℓ` has `n₁ n₂` sites, the product of the lengths of its
arcs. -/
private theorem spatial_card_cell (G : CellGrid l) (I : Fin G.k₁ × Fin G.k₂) {a₁ a₂ : ZMod l}
    {n₁ n₂ : ℕ} (hn₁ : n₁ ≤ l) (hn₂ : n₂ ≤ l) (h₁ : ∀ t, G.cx t = I.1 ↔ (t - a₁).val < n₁)
    (h₂ : ∀ t, G.cy t = I.2 ↔ (t - a₂).val < n₂) :
    (Finset.univ.filter fun a : Site l => G.cell a = I).card = n₁ * n₂ := by
  have e : (Finset.univ.filter fun a : Site l => G.cell a = I) =
      (Finset.univ.filter fun t : ZMod l => (t - a₁).val < n₁) ×ˢ
        (Finset.univ.filter fun t : ZMod l => (t - a₂).val < n₂) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, CellGrid.cell,
      Prod.ext_iff, h₁, h₂]
  rw [e, Finset.card_product, spatial_card_arc a₁ hn₁, spatial_card_arc a₂ hn₂]

/-! ### The facts for the transfer to the host -/

/-- At a positive root of (4.2) at `E = 0` for Hermitian `ℋ` with `min Im ν ≥ 1/2`,
`β ≤ 4`: `1/2 ≤ |ν_x| = |G_xx| ≤ ‖G‖ ≤ 2/β` (Section 17.2). -/
theorem root_beta_le {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) (hy : ∀ x, 1 / 2 ≤ (ν x).im) :
    β ≤ 4 := by
  have hGK : (H - diagonal (fun z => (β : ℂ) * ν z)) * (fieldPencil H 0 β ν)⁻¹ = 1 := by
    have e : fieldPencil H 0 β ν = H - diagonal (fun z => (β : ℂ) * ν z) := by
      rw [root_pencil_eq]
      simp
    rw [← e]
    exact mul_nonsing_inv _ hν.1
  have x : Site l := 0
  have hw := Ward.weighted_row hH hGK x
  have hGx : (fieldPencil H 0 β ν)⁻¹ x x = ν x := (hν.2.1 x).symm
  simp only [Complex.im_ofReal_mul] at hw
  rw [hGx] at hw
  have hy := hν.2.2
  have hterm : β * (ν x).im * ‖ν x‖ ^ 2 ≤
      ∑ z, β * (ν z).im * ‖(fieldPencil H 0 β ν)⁻¹ x z‖ ^ 2 := by
    have := Finset.single_le_sum (f := fun z => β * (ν z).im * ‖(fieldPencil H 0 β ν)⁻¹ x z‖ ^ 2)
      (fun z _ => mul_nonneg (mul_pos hβ (hy z)).le (sq_nonneg _)) (Finset.mem_univ x)
    simpa only [hGx] using this
  have hn : (ν x).im ≤ ‖ν x‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h2 : (ν x).im ^ 2 ≤ ‖ν x‖ ^ 2 := pow_le_pow_left₀ (hy x).le hn 2
  have h1 : β * (ν x).im * ‖ν x‖ ^ 2 ≤ (ν x).im := le_of_le_of_eq hterm hw.symm
  have h3 : β * (ν x).im ^ 2 ≤ 1 := by
    have h4 : β * (ν x).im * (ν x).im ^ 2 ≤ (ν x).im :=
      (mul_le_mul_of_nonneg_left h2 (mul_pos hβ (hy x)).le).trans h1
    have h5 : (ν x).im * (β * (ν x).im ^ 2) ≤ (ν x).im * 1 := by nlinarith
    exact le_of_mul_le_mul_left h5 (hy x)
  have h6 : 1 / 4 ≤ (ν x).im ^ 2 := by nlinarith [hy x, ‹∀ x, 1 / 2 ≤ (ν x).im› x]
  nlinarith

/-- At a positive root of (4.2) at `E = 0` for real symmetric `ℋ` and `K > 0`, the
node data `(c, D)` of `(K, β, G(ν), ν)` are Markov: `c > 0`, `D` symmetric and nonnegative, and
`Σ_z D_xz c_z = 1` by the Ward identity `Im G = β G diag(y) G*` (Section 17.3). -/
theorem resp_isMarkov {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {K β : ℝ} (hK : 0 < K)
    (hβ : 0 < β) {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν) :
    (SpatialData.ofResp (resp K β H ν)).IsMarkov := by
  obtain ⟨hHh, hHr⟩ := hH
  have hy : ∀ a, 0 < (resp K β H ν).y a := hν.2.2
  have hh : (resp K β H ν).h = β / K := rfl
  have hmass : ∀ a, (resp K β H ν).mass a = β / K * (ν a).im ^ 2 := fun a => rfl
  have hmpos : ∀ a, 0 < (resp K β H ν).mass a := fun a => by
    rw [hmass]
    exact mul_pos (div_pos hβ hK) (pow_pos (hy a) 2)
  have hG : (resp K β H ν).G = (fieldPencil H 0 β ν)⁻¹ := rfl
  -- the resolvent and `C` are symmetric
  have hGsym : ∀ x z, (resp K β H ν).G z x = (resp K β H ν).G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hHh hHr hν.1 x z
  have hCsym : ∀ a b, (resp K β H ν).C b a = (resp K β H ν).C a b := fun a b => by
    simp only [RespData.C, of_apply, hGsym a b]
    ring
  have hDsym : ∀ a b, (resp K β H ν).D b a = (resp K β H ν).D a b := fun a b => by
    unfold RespData.D
    rw [hCsym]
    ring
  -- `|C_ab|² = β² y_a y_b |G_ab|²`
  have hCn : ∀ a b, ‖(resp K β H ν).C a b‖ ^ 2 =
      β ^ 2 * (ν a).im * (ν b).im * ‖(resp K β H ν).G a b‖ ^ 2 := fun a b => by
    have ha : Real.sqrt ((ν a).im) ^ 2 = (ν a).im := Real.sq_sqrt (hy a).le
    have hb : Real.sqrt ((ν b).im) ^ 2 = (ν b).im := Real.sq_sqrt (hy b).le
    have e : (resp K β H ν).C a b = (β : ℂ) * ((Real.sqrt (ν a).im : ℝ) : ℂ) *
        (resp K β H ν).G a b * ((Real.sqrt (ν b).im : ℝ) : ℂ) := rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hβ,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      mul_pow, ha, hb]
    ring
  -- the Ward identity `Im G_aa = β Σ_b y_b |G_ab|²`
  have hGK : (H - diagonal (fun z => (β : ℂ) * ν z)) * (resp K β H ν).G = 1 := by
    have e : fieldPencil H 0 β ν = H - diagonal (fun z => (β : ℂ) * ν z) := by
      rw [root_pencil_eq]
      simp
    rw [hG, ← e]
    exact mul_nonsing_inv _ hν.1
  have hw : ∀ a, (ν a).im = ∑ b, β * (ν b).im * ‖(resp K β H ν).G a b‖ ^ 2 := fun a => by
    have h := Ward.weighted_row hHh hGK a
    simp only [Complex.im_ofReal_mul] at h
    have hGa : (resp K β H ν).G a a = ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    rw [hGa] at h
    exact h
  refine ⟨hmpos, ?_, fun a b => ?_, fun a => ?_⟩
  · ext a b
    simp only [SpatialData.ofResp, transpose_apply, of_apply]
    exact hDsym a b
  · simp only [SpatialData.ofResp, of_apply]
    unfold RespData.D
    exact div_nonneg (sq_nonneg _)
      (mul_pos (mul_pos hK (hmpos a)) (hmpos b)).le
  · simp only [SpatialData.ofResp, of_apply]
    have e : ∀ b, (resp K β H ν).D a b * (resp K β H ν).mass b =
        β * (ν b).im * ‖(resp K β H ν).G a b‖ ^ 2 / (ν a).im := fun b => by
      have ha := (hy a).ne'
      have hb := (hy b).ne'
      have hm : (resp K β H ν).m = K := rfl
      unfold RespData.D
      rw [hCn, hmass, hmass, hm]
      field_simp
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.sum_div, ← hw a, div_self (hν.2.2 a).ne']

/-- The moments `J_j` of `(K, β, G(ν), ν)` in the units of Section 17 are the moments of its node
data at the length `ℓ = (K/β)^{1/2}` (Section 17.2). -/
theorem resp_Jmom {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) (H : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) (j : ℕ) :
    (SpatialData.ofResp (resp K β H ν)).Jmom (Real.sqrt (K / β)) j = (resp K β H ν).J j := by
  unfold SpatialData.Jmom RespData.J
  congr 1
  funext a
  refine Finset.sum_congr rfl fun b _ => ?_
  have hh : (resp K β H ν).h = β / K := rfl
  simp only [SpatialData.ofResp, of_apply, SpatialData.rho, RespData.rho, hh]
  rw [div_eq_mul_inv, ← Real.sqrt_inv, inv_div]

/-- For a field within `1/2` of a scalar `w` with `Im w = 1`, `1 ≤ K/β` and `ℓ = (K/β)^{1/2}` at
most the side: `c(B(x, Rℓ)) ≤ 9(1 + R)²`, and every cell of a grid comparable to `ℓ` with
`κ₋ = 1/3`, `κ₊ = 1` has mass in `[1/36, 9/4]` (Section 17.3). -/
theorem resp_bounds {K β : ℝ} (hβ : 0 < β) (hKβ : 1 ≤ K / β) (hl : Real.sqrt (K / β) ≤ l)
    (H : Matrix (Site l) (Site l) ℂ) {ν : Site l → ℂ} {w : ℂ} (hw : w.im = 1)
    (hν : ∀ x, ‖ν x - w‖ ≤ 1 / 2) :
    BallMassLe (SpatialData.ofResp (resp K β H ν)) (Real.sqrt (K / β)) 9 ∧
      ∀ G : CellGrid l, G.Comparable (1 / 3) 1 (Real.sqrt (K / β)) → ∀ I,
        1 / 36 ≤ G.cellMass (SpatialData.ofResp (resp K β H ν)).c I ∧
          G.cellMass (SpatialData.ofResp (resp K β H ν)).c I ≤ 9 / 4 := by
  have hK : 0 < K := by
    have := (le_div_iff₀ hβ).1 hKβ
    linarith
  have hℓ1 : 1 ≤ Real.sqrt (K / β) := Real.one_le_sqrt.2 hKβ
  have hℓsq : Real.sqrt (K / β) ^ 2 = K / β := Real.sq_sqrt (div_pos hK hβ).le
  have hhl : β / K * Real.sqrt (K / β) ^ 2 = 1 := by
    rw [hℓsq]
    field_simp
  have hh0 : 0 < β / K := div_pos hβ hK
  have hmass : ∀ a, (SpatialData.ofResp (resp K β H ν)).c a = β / K * (ν a).im ^ 2 :=
    fun a => rfl
  have hy : ∀ a, 1 / 2 ≤ (ν a).im ∧ (ν a).im ≤ 3 / 2 := fun a => by
    have h1 : |(ν a - w).im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans (hν a)
    rw [Complex.sub_im, hw, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hc : ∀ a, β / K / 4 ≤ (SpatialData.ofResp (resp K β H ν)).c a ∧
      (SpatialData.ofResp (resp K β H ν)).c a ≤ 9 * (β / K) / 4 := fun a => by
    rw [hmass]
    obtain ⟨h1, h2⟩ := hy a
    constructor <;> nlinarith
  refine ⟨fun x R hR => ?_, fun G hG I => ?_⟩
  · -- the ball mass bound
    have hRl : 0 ≤ R * Real.sqrt (K / β) := mul_nonneg hR (by linarith)
    set ρ := ⌊R * Real.sqrt (K / β)⌋₊ with hρ
    have hset : ∀ b, (torusDist x b : ℝ) ≤ R * Real.sqrt (K / β) ↔ torusDist x b ≤ ρ :=
      fun b => (Nat.le_floor_iff hRl).symm
    have hρle : (ρ : ℝ) ≤ R * Real.sqrt (K / β) := Nat.floor_le hRl
    have hcard := spatial_card_ball x ρ
    have hcard' : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ ρ).card : ℝ) ≤
        (2 * R * Real.sqrt (K / β) + 1) ^ 2 := by
      have : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ ρ).card : ℝ) ≤
          (2 * (ρ : ℝ) + 1) ^ 2 := by exact_mod_cast hcard
      exact this.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    calc ∑ b, (if (torusDist x b : ℝ) ≤ R * Real.sqrt (K / β) then
          (SpatialData.ofResp (resp K β H ν)).c b else 0)
        = ∑ b ∈ Finset.univ.filter (fun z : Site l => torusDist x z ≤ ρ),
            (SpatialData.ofResp (resp K β H ν)).c b := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun b _ => by simp only [hset]
      _ ≤ ((Finset.univ.filter fun z : Site l => torusDist x z ≤ ρ).card : ℝ) *
            (9 * (β / K) / 4) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ fun b _ => (hc b).2
      _ ≤ (2 * R * Real.sqrt (K / β) + 1) ^ 2 * (9 * (β / K) / 4) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ ≤ 9 * (1 + R) ^ 2 := by
          have h1 : 2 * R * Real.sqrt (K / β) + 1 ≤ 2 * Real.sqrt (K / β) * (1 + R) := by
            nlinarith
          have h2 : (2 * R * Real.sqrt (K / β) + 1) ^ 2 ≤ (2 * Real.sqrt (K / β) * (1 + R)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 : (2 * Real.sqrt (K / β) * (1 + R)) ^ 2 * (9 * (β / K) / 4) =
              9 * (1 + R) ^ 2 * (β / K * Real.sqrt (K / β) ^ 2) := by ring
          rw [hhl, mul_one] at h3
          nlinarith
  · -- the cell masses
    obtain ⟨a₁, n₁, hn₁, hn₁l, hmem₁, hlo₁, hhi₁⟩ := hG.1 I.1
    obtain ⟨a₂, n₂, hn₂, hn₂l, hmem₂, hlo₂, hhi₂⟩ := hG.2 I.2
    have hcard := spatial_card_cell G I hn₁l hn₂l hmem₁ hmem₂
    have hlo : ∀ n : ℕ, (1 / 3 * Real.sqrt (K / β) ≤ n ∨ n = l) →
        Real.sqrt (K / β) / 3 ≤ n := fun n h => by
      rcases h with h | h
      · linarith
      · rw [h]
        linarith
    have l1 := hlo n₁ hlo₁
    have l2 := hlo n₂ hlo₂
    rw [one_mul] at hhi₁ hhi₂
    have hsum : G.cellMass (SpatialData.ofResp (resp K β H ν)).c I =
        ∑ a ∈ Finset.univ.filter (fun a : Site l => G.cell a = I),
          (SpatialData.ofResp (resp K β H ν)).c a := by
      rw [CellGrid.cellMass, Finset.sum_filter]
    have hcardR : ((Finset.univ.filter fun a : Site l => G.cell a = I).card : ℝ) =
        (n₁ : ℝ) * n₂ := by
      rw [hcard]
      push_cast
      ring
    have hprod_lo : (Real.sqrt (K / β) / 3) * (Real.sqrt (K / β) / 3) ≤ (n₁ : ℝ) * n₂ :=
      mul_le_mul l1 l2 (by positivity) (by positivity)
    have hprod_hi : (n₁ : ℝ) * n₂ ≤ Real.sqrt (K / β) * Real.sqrt (K / β) :=
      mul_le_mul hhi₁ hhi₂ (by positivity) (by linarith)
    rw [hsum]
    constructor
    · have h := Finset.card_nsmul_le_sum (Finset.univ.filter fun a : Site l => G.cell a = I)
        (SpatialData.ofResp (resp K β H ν)).c (β / K / 4) fun a _ => (hc a).1
      rw [nsmul_eq_mul, hcardR] at h
      have : β / K / 4 * (Real.sqrt (K / β) / 3 * (Real.sqrt (K / β) / 3)) = 1 / 36 := by
        have e : β / K / 4 * (Real.sqrt (K / β) / 3 * (Real.sqrt (K / β) / 3)) =
            (β / K * Real.sqrt (K / β) ^ 2) / 36 := by ring
        rw [e, hhl]
      nlinarith
    · have h := Finset.sum_le_card_nsmul (Finset.univ.filter fun a : Site l => G.cell a = I)
        (SpatialData.ofResp (resp K β H ν)).c (9 * (β / K) / 4) fun a _ => (hc a).2
      rw [nsmul_eq_mul, hcardR] at h
      have : (Real.sqrt (K / β) * Real.sqrt (K / β)) * (9 * (β / K) / 4) = 9 / 4 := by
        have e : (Real.sqrt (K / β) * Real.sqrt (K / β)) * (9 * (β / K) / 4) =
            9 * (β / K * Real.sqrt (K / β) ^ 2) / 4 := by ring
        rw [e, hhl]
        norm_num
      nlinarith

/-- The global mixed bound of (17.2) from the weighted bound at `v = 3`: if every
rectangle `I` of sides at most `ℓ = h^{−1/2} ≥ 1` has `‖diag((1 + ρ_{·I})^3) C 1_I‖_mix ≤ W`, then
`‖C‖_mix ≤ 123 W`, since `27 (1 + 8(ζ(2) − ζ(3))) ≤ 123` (Section 17.2). -/
theorem spatial_global (d : RespData l) (W : ℝ) (hc : ∀ x, 0 < d.mass x) (hh : 0 < d.h)
    (hh1 : d.h ≤ 1)
    (hW : ∀ (s : Site l) (w₁ w₂ : ℕ), 1 ≤ w₁ → 1 ≤ w₂ → (w₁ : ℝ) * Real.sqrt d.h ≤ 1 →
      (w₂ : ℝ) * Real.sqrt d.h ≤ 1 → MixLe d.mass (weighted d 3 (rect s w₁ w₂) d.C) W) :
    MixLe d.mass d.C (123 * W) := by
  have hs0 : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hs1 : Real.sqrt d.h ≤ 1 := (Real.sqrt_le_sqrt hh1).trans_eq Real.sqrt_one
  have hone : ((1 : ℕ) : ℝ) * Real.sqrt d.h ≤ 1 := by rw [Nat.cast_one, one_mul]; exact hs1
  -- `W ≥ 0`, from the cell `{0}` and the unit vector at `0`
  have hW0 : 0 ≤ W := by
    set e : Site l → ℂ := fun y => if y = 0 then 1 else 0 with he
    have h := hW 0 1 1 le_rfl le_rfl hone hone e
    have hpos : 0 < wNorm (4 / 3) d.mass e := by
      have h4 := spatial_wNorm43_pow d.mass hc e
      have hS : 0 < ∑ a, d.mass a ^ (1 / 3 : ℝ) * ‖e a‖ ^ (4 / 3 : ℝ) := by
        have h0 : d.mass 0 ^ (1 / 3 : ℝ) * ‖e 0‖ ^ (4 / 3 : ℝ) ≤
            ∑ a, d.mass a ^ (1 / 3 : ℝ) * ‖e a‖ ^ (4 / 3 : ℝ) :=
          Finset.single_le_sum (f := fun a => d.mass a ^ (1 / 3 : ℝ) * ‖e a‖ ^ (4 / 3 : ℝ))
            (fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
              (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.mem_univ 0)
        have h1 : 0 < d.mass 0 ^ (1 / 3 : ℝ) * ‖e 0‖ ^ (4 / 3 : ℝ) := by
          have e0 : e 0 = 1 := by simp [he]
          rw [e0, norm_one, Real.one_rpow, mul_one]
          exact Real.rpow_pos_of_pos (hc 0) _
        linarith
      rcases (spatial_wNorm43_nonneg d.mass hc e).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h4
        have : (0 : ℝ) < (∑ a, d.mass a ^ (1 / 3 : ℝ) * ‖e a‖ ^ (4 / 3 : ℝ)) ^ 3 := by positivity
        linarith [show (0 : ℝ) ^ 4 = 0 by norm_num]
    have h0 := spatial_wNorm4_nonneg d.mass hc
      (weighted d 3 (rect 0 1 1) d.C *ᵥ e)
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hpos]
  -- the cyclic subdivision at the base length `p = ⌈ℓ/3⌉`, `ℓ = h^{−1/2}`
  have hℓ : 1 ≤ (Real.sqrt d.h)⁻¹ := (one_le_inv₀ hs0).2 hs1
  obtain ⟨hp, hp3, hlen⟩ := spatial_ceil_facts hℓ
  set p := ⌈(Real.sqrt d.h)⁻¹ / 3⌉₊ with hpdef
  have hps : 1 ≤ 3 * p * Real.sqrt d.h := by
    have h1 : (Real.sqrt d.h)⁻¹ * Real.sqrt d.h = 1 := inv_mul_cancel₀ hs0.ne'
    have h2 : (Real.sqrt d.h)⁻¹ ≤ 3 * p := by linarith
    nlinarith
  have hlen' : ∀ i : Fin (spatial_arcCount l p),
      1 ≤ spatial_arcLen l p i.val ∧ (spatial_arcLen l p i.val : ℝ) * Real.sqrt d.h ≤ 1 :=
    fun i => by
      obtain ⟨h1, -, h3, -⟩ := spatial_arcLen_bounds hp i.isLt
      refine ⟨h1, ?_⟩
      have h4 := hlen _ h3
      have h5 : (Real.sqrt d.h)⁻¹ * Real.sqrt d.h = 1 := inv_mul_cancel₀ hs0.ne'
      nlinarith
  have : NeZero (spatial_arcCount l p) :=
    ⟨by have := (spatial_arcCount_facts (l := l) hp (NeZero.pos l)).1; omega⟩
  have hmix := spatial_mix_of_cover d.mass hc d.C
    (fun I : Fin (spatial_arcCount l p) × Fin (spatial_arcCount l p) =>
      rect (spatial_arcStart l p I.1.val, spatial_arcStart l p I.2.val)
        (spatial_arcLen l p I.1.val) (spatial_arcLen l p I.2.val))
    (fun y => (spatial_arc l p y.1, spatial_arc l p y.2)) (fun I y => spatial_cell_mem hp I y)
    (fun I z => (1 + setDist (rect (spatial_arcStart l p I.1.val, spatial_arcStart l p I.2.val)
        (spatial_arcLen l p I.1.val) (spatial_arcLen l p I.2.val)) z * Real.sqrt d.h) ^ 3)
    (fun I z => (spatial_cell_weight hp hs0 hps I z).1) 112 W (by norm_num) hW0
    (fun z => (Finset.sum_le_sum fun I _ => (spatial_cell_weight hp hs0 hps I z).2).trans
      (spatial_sumF_grid _ _))
    (fun I => hW _ _ _ (hlen' I.1).1 (hlen' I.2).1 (hlen' I.1).2 (hlen' I.2).2)
  intro x
  exact (hmix x).trans (mul_le_mul_of_nonneg_right (by linarith)
    (spatial_wNorm43_nonneg d.mass hc x))

/-- Every torus carries a grid comparable to `ℓ ≥ 1` with `κ₋ = 1/3`, `κ₊ = 1` whose arcs are
cyclically ordered on both axes (Section 17.3). -/
theorem grid_cyclic_exists (ℓ : ℝ) (hℓ : 1 ≤ ℓ) :
    ∃ G : CellGrid l, G.Comparable (1 / 3) 1 ℓ ∧
      (∀ t : ZMod l, (G.cx (t + 1)).val = (G.cx t).val ∨
        (G.cx (t + 1)).val = ((G.cx t).val + 1) % G.k₁) ∧
      ∀ t : ZMod l, (G.cy (t + 1)).val = (G.cy t).val ∨
        (G.cy (t + 1)).val = ((G.cy t).val + 1) % G.k₂ := by
  obtain ⟨hp, hp3, hlen⟩ := spatial_ceil_facts hℓ
  have hA : ArcComparable (spatial_arc l ⌈ℓ / 3⌉₊) (1 / 3) 1 ℓ := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := spatial_arcLen_bounds hp i.isLt
    refine ⟨spatial_arcStart l ⌈ℓ / 3⌉₊ i.val, spatial_arcLen l ⌈ℓ / 3⌉₊ i.val, h1, h2,
      fun t => ?_, ?_, ?_⟩
    · rw [← spatial_arc_mem hp i.isLt t, Fin.ext_iff]
    · rcases h4 with h4 | h4
      · left
        have : (⌈ℓ / 3⌉₊ : ℝ) ≤ spatial_arcLen l ⌈ℓ / 3⌉₊ i.val := by exact_mod_cast h4
        linarith
      · exact Or.inr h4
    · rw [one_mul]
      exact hlen _ h3
  exact ⟨⟨spatial_arcCount l ⌈ℓ / 3⌉₊, spatial_arcCount l ⌈ℓ / 3⌉₊, spatial_arc l ⌈ℓ / 3⌉₊,
    spatial_arc l ⌈ℓ / 3⌉₊⟩, ⟨hA, hA⟩, fun t => spatial_arc_ord hp t,
    fun t => spatial_arc_ord hp t⟩

end SpatialFile

end Anderson2D.Host
