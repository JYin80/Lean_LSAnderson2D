module

public import AndersonEdge.Chart.Interface
public import AndersonEdge.Chart.Main
public import AndersonEdge.Screen.Height
public import AndersonEdge.Screen.Selection

/-!
# Auxiliary pins by charts

The charts of Proposition 23 [pr:chart] in the cells of ring and gap, with `u^{120}` candidates in
each cell, §51.2 [sub:screen-2].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Screen

open Chart Packet Readings

/-! ### Squares of sites on the torus -/

/-- The site at the integer position `(i, k)` from `a`. -/
def auxChart_at {N : ℕ} (a : Site N) (i k : ℤ) : Site N := (a.1 + (i : ZMod N), a.2 + (k : ZMod N))

/-- The site at the position `p` of the square with corner `a`. -/
def auxChart_site {N n : ℕ} (a : Site N) (p : Sq n) : Site N := auxChart_at a p.1.val p.2.val

private theorem auxChart_val {N : ℕ} [NeZero N] {w : ZMod N} {k : ℤ} (hw : w = (k : ZMod N))
    (a : 2 ≤ |k|) (b : |k| + 2 ≤ N) : 2 ≤ w.val := by
  have e : ((w.val : ℕ) : ℤ) = k % N := by rw [hw, ZMod.val_intCast]
  rcases abs_cases k with ⟨c, d⟩ | ⟨c, d⟩
  · rw [Int.emod_eq_of_lt d (by omega)] at e
    omega
  · have h : k % N = k + N := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

private theorem auxChart_cyc {N : ℕ} [NeZero N] {x y : ZMod N} {z : ℤ}
    (h : x - y = (z : ZMod N)) (h2 : 2 ≤ |z|) (h3 : |z| + 2 ≤ N) : 2 ≤ cyclicDist x y := by
  refine le_min (auxChart_val h h2 h3) (auxChart_val (k := -z) ?_ (by rwa [abs_neg])
    (by rwa [abs_neg]))
  rw [← neg_sub, h, Int.cast_neg]

private theorem auxChart_mem_box {N n : ℕ} (a x : Site N) :
    x ∈ latBox a n n ↔ ∃ p : Sq n, auxChart_site a p = x := by
  simp only [latBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, auxChart_site,
    auxChart_at, Int.cast_natCast, Prod.exists]
  constructor
  · rintro ⟨i, k, ⟨hi, hk⟩, h⟩
    exact ⟨⟨i, hi⟩, ⟨k, hk⟩, h⟩
  · rintro ⟨i, k, h⟩
    exact ⟨i, k, ⟨i.isLt, k.isLt⟩, h⟩

private theorem auxChart_cast {N : ℕ} {i k : ℤ} (h : |i - k| < N) :
    (i : ZMod N) = (k : ZMod N) ↔ i = k := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub i k N).1 e
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rwa [abs_sub_comm])
  omega

/-- Positions at distance less than the side of the torus are different sites. -/
private theorem auxChart_at_inj {N : ℕ} (a : Site N) {i k i' k' : ℤ} (h : |i - i'| < N)
    (h' : |k - k'| < N) : auxChart_at a i k = auxChart_at a i' k' ↔ i = i' ∧ k = k' := by
  simp only [auxChart_at, Prod.mk.injEq, add_right_inj, auxChart_cast h, auxChart_cast h']

private theorem auxChart_site_inj {N n : ℕ} (hn : n ≤ N) (a : Site N) :
    Function.Injective (auxChart_site (n := n) a) := by
  intro p q h
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have h3 := q.1.isLt
  have h4 := q.2.isLt
  obtain ⟨e1, e2⟩ := (auxChart_at_inj a (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)).1 h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem auxChart_box_card {N n : ℕ} (hn : n ≤ N) (a : Site N) :
    (latBox a n n).card = n ^ 2 := by
  classical
  have h : latBox a n n = Finset.univ.image (auxChart_site (n := n) a) := by
    ext x
    rw [auxChart_mem_box]
    simp
  rw [h, Finset.card_image_of_injective _ (auxChart_site_inj hn a), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- The candidates in one cell: disjoint squares of side `n`, not next to each other, in a rectangle
of scale `u^{-20}`. -/
theorem candidate_squares : ∀ B : ℝ, 4 ≤ B → ∃ u₀ : ℝ, ∀ u M : ℝ, u₀ ≤ u → u ≤ M →
    ∀ (N : ℕ) [NeZero N] (n : ℕ) (Q : Finset (Site N)), 1 ≤ n →
    (n : ℝ) ≤ 40 * Real.sqrt M * u ^ (-(24 * B)) → u ^ (24 * B) ≤ Real.sqrt M →
    IsBox (Real.sqrt (u / M)) (u ^ (-20 : ℝ)) 16 Q →
    ∃ a : Fin ⌈u ^ (120 : ℝ)⌉₊ → Site N,
      (∀ i, latBox (a i) n n ⊆ Q ∧ (latBox (a i) n n).card = n ^ 2) ∧
      ∀ i j, i ≠ j → ∀ x ∈ latBox (a i) n n, ∀ y ∈ latBox (a j) n n, 2 ≤ torusDist x y := by
  intro B hB
  refine ⟨2, fun u M hu huM N _ n Q hn hnM _ hQ => ?_⟩
  obtain ⟨a, m₁, m₂, rfl, -, -, hN₁, hN₂, h1, -, h2, -⟩ := hQ
  have u0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hM0 : 0 < M := by linarith
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  set k : ℕ := ⌈u ^ (60 : ℝ)⌉₊ with hk
  have hk1 : u ^ (60 : ℝ) ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ 2 * u ^ (60 : ℝ) := by
    have h3 := (Nat.ceil_lt_add_one (show 0 ≤ u ^ (60 : ℝ) by positivity)).le
    have h4 : 1 ≤ u ^ (60 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    linarith
  -- the side of the cell contains `k` steps
  have room : ∀ m : ℕ, u ^ (-20 : ℝ) / 16 ≤ Real.sqrt (u / M) * m → 2 * n * k ≤ m := by
    intro m hm
    have e1 : Real.sqrt (u / M) ≤ u / Real.sqrt M := by
      rw [Real.sqrt_div u0.le]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨u0.le, by nlinarith⟩) hsM.le
    have e2 : u ^ (-20 : ℝ) / 16 ≤ u / Real.sqrt M * m :=
      hm.trans (mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _))
    have e3 : u ^ (-20 : ℝ) / 16 * Real.sqrt M ≤ u * m := by
      rw [div_mul_eq_mul_div] at e2
      exact (le_div_iff₀ hsM).1 e2
    have e4 : (n : ℝ) ≤ 40 * Real.sqrt M * u ^ (-96 : ℝ) := by
      refine hnM.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have r1 : u ^ (-20 : ℝ) = (u ^ 20)⁻¹ := by
      rw [Real.rpow_neg u0.le]; norm_num [Real.rpow_ofNat]
    have r2 : u ^ (-96 : ℝ) = (u ^ 96)⁻¹ := by
      rw [Real.rpow_neg u0.le]; norm_num [Real.rpow_ofNat]
    have r3 : u ^ (60 : ℝ) = u ^ 60 := by norm_num [Real.rpow_ofNat]
    rw [r1] at e3
    rw [r2] at e4
    rw [r3] at hk2
    have e5 : (n : ℝ) * u ^ 96 ≤ 40 * Real.sqrt M := by
      rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at e4
    have e6 : Real.sqrt M ≤ 16 * (u ^ 21 * m) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num), inv_mul_le_iff₀ (by positivity)] at e3
      calc _ ≤ _ := e3
        _ = _ := by ring
    have e7 : (2560 : ℝ) ≤ u ^ 15 := by
      calc (2560 : ℝ) ≤ 2 ^ 15 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hu 15
    have e8 : (2 * n * k : ℝ) * u ^ 36 ≤ m * u ^ 36 := by
      have f1 : (2 * n * k : ℝ) * u ^ 36 ≤ 4 * (n * u ^ 96) := by
        calc (2 * n * k : ℝ) * u ^ 36 ≤ 2 * n * (2 * u ^ 60) * u ^ 36 := by gcongr
          _ = _ := by ring
      have f2 : 2560 * (u ^ 21 * (m : ℝ)) ≤ u ^ 15 * (u ^ 21 * m) :=
        mul_le_mul_of_nonneg_right e7 (by positivity)
      calc _ ≤ 4 * (n * u ^ 96) := f1
        _ ≤ 2560 * (u ^ 21 * m) := by linarith
        _ ≤ _ := f2
        _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_right e8 (by positivity)
  have hr₁ := room m₁ h1
  have hr₂ := room m₂ h2
  have hk0 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hnk : 2 * n ≤ 2 * n * k := Nat.le_mul_of_pos_right _ hk0
  have hcard : ⌈u ^ (120 : ℝ)⌉₊ ≤ k * k := by
    refine Nat.ceil_le.2 ?_
    rw [show (120 : ℝ) = 60 + 60 by norm_num, Real.rpow_add u0]
    push_cast
    exact mul_le_mul hk1 hk1 (by positivity) (Nat.cast_nonneg _)
  obtain ⟨g⟩ : Nonempty (Fin ⌈u ^ (120 : ℝ)⌉₊ ↪ Fin k × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  have step : ∀ {i r : ℕ}, i < k → r < n → 2 * n * i + r + n < 2 * n * k := by
    intro i r hi hr
    have := Nat.mul_le_mul_left (2 * n) hi
    rw [Nat.mul_succ] at this
    omega
  refine ⟨fun i => auxChart_at a ((2 * n * (g i).1.val : ℕ) : ℤ) ((2 * n * (g i).2.val : ℕ) : ℤ),
    fun i => ⟨fun x hx => ?_, auxChart_box_card (by omega) _⟩, fun i j hij x hx y hy => ?_⟩
  · obtain ⟨p, rfl⟩ := (auxChart_mem_box _ _).1 hx
    have s1 := step (g i).1.isLt p.1.isLt
    have s2 := step (g i).2.isLt p.2.isLt
    refine Finset.mem_image.2 ⟨(2 * n * (g i).1.val + p.1.val, 2 * n * (g i).2.val + p.2.val),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp only; omega),
        Finset.mem_range.2 (by dsimp only; omega)⟩, ?_⟩
    simp only [auxChart_site, auxChart_at, Int.cast_natCast, Nat.cast_add, add_assoc]
  · obtain ⟨p, rfl⟩ := (auxChart_mem_box _ _).1 hx
    obtain ⟨q, rfl⟩ := (auxChart_mem_box _ _).1 hy
    have key : ∀ (c : ZMod N) (i j : Fin k) (r t : Fin n), i ≠ j →
        2 ≤ cyclicDist (c + (((2 * n * i.val : ℕ) : ℤ) : ZMod N) + ((r.val : ℤ) : ZMod N))
          (c + (((2 * n * j.val : ℕ) : ℤ) : ZMod N) + ((t.val : ℤ) : ZMod N)) := by
      intro c i j r t hne
      have s1 := step i.isLt r.isLt
      have s2 := step j.isLt t.isLt
      have hr := r.isLt
      have ht := t.isLt
      have s3 : 2 * n * i.val + 2 * n ≤ 2 * n * j.val ∨ 2 * n * j.val + 2 * n ≤ 2 * n * i.val := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : i.val ≠ j.val) with h | h
        · left; exact Nat.mul_le_mul_left (2 * n) h
        · right; exact Nat.mul_le_mul_left (2 * n) h
      refine auxChart_cyc (z := ((2 * n * i.val : ℕ) : ℤ) + r.val -
        (((2 * n * j.val : ℕ) : ℤ) + t.val)) (by push_cast; ring) ?_ ?_
      · rw [le_abs]; omega
      · rw [← le_sub_iff_add_le, abs_le]; omega
    by_cases h : (g i).1 = (g j).1
    · have h' : (g i).2 ≠ (g j).2 := fun h' => hij (g.injective (Prod.ext h h'))
      exact (key a.2 _ _ p.2 q.2 h').trans (le_max_right _ _)
    · exact (key a.1 _ _ p.1 q.1 h).trans (le_max_left _ _)

/-! ### One square on the torus, §51.2 [sub:screen-2] -/

private theorem auxChart_vlen_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vlen v :=
  Real.sqrt_nonneg _

private theorem auxChart_vlen_comp {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (v : ι → ℝ) : vlen (v ∘ f) ≤ vlen v := by
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖v i‖ ^ 2)
    (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)) fun _ _ _ => sq_nonneg _
  rwa [Finset.sum_map] at h

private theorem auxChart_vlen_extend {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → ι}
    (hg : Function.Injective g) (v : κ → ℝ) : vlen (Function.extend g v 0) = vlen v := by
  unfold vlen
  refine congrArg Real.sqrt (Fintype.sum_of_injective g hg (fun k => ‖v k‖ ^ 2)
    (fun i => ‖Function.extend g v 0 i‖ ^ 2) (fun i hi => ?_) fun k => ?_).symm
  · simp [Function.extend_apply' _ _ _ hi]
  · simp [hg.extend_apply]

/-- The matrix of two injective families of sites, with entry one where they meet. -/
def auxChart_meet {V β γ : Type*} [DecidableEq V] (f : β → V) (g : γ → V) : Matrix β γ ℝ :=
  Matrix.of fun e z => if g z = f e then 1 else 0

private theorem auxChart_meet_le {V β γ : Type*} [Finite V] [DecidableEq V] [Fintype β]
    [Fintype γ] {f : β → V} {g : γ → V} (hf : Function.Injective f) (hg : Function.Injective g) :
    OpLe (auxChart_meet f g) 1 := by
  have := Fintype.ofFinite V
  intro v
  have e : (auxChart_meet f g).mulVec v = Function.extend g v 0 ∘ f := by
    funext b
    simp only [Matrix.mulVec, dotProduct, auxChart_meet, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, Function.comp_apply]
    by_cases h : ∃ z, g z = f b
    · obtain ⟨z, hz⟩ := h
      rw [← hz, hg.extend_apply, Finset.sum_eq_single z]
      · simp
      · intro w _ hw
        exact ite_eq_right fun h => hw (hg h)
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Function.extend_apply' _ _ _ h]
      exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h' => h ⟨z, h'⟩
  rw [e, one_mul]
  exact (auxChart_vlen_comp hf _).trans_eq (auxChart_vlen_extend hg v)

private theorem auxChart_meet_transpose {V β γ : Type*} [DecidableEq V] (f : β → V) (g : γ → V) :
    (auxChart_meet f g).transpose = auxChart_meet g f := by
  ext z e
  simp only [Matrix.transpose_apply, auxChart_meet, Matrix.of_apply, eq_comm]

private theorem auxChart_sandwich {V β γ : Type*} [Finite V] [DecidableEq V] [Fintype β]
    [Fintype γ] {f : β → V} {g : γ → V} (hf : Function.Injective f) (hg : Function.Injective g)
    {D : Matrix β β ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hD : OpLe D ε) :
    OpLe ((auxChart_meet f g).transpose * D * auxChart_meet f g) ε := by
  intro v
  rw [auxChart_meet_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 := auxChart_meet_le hg hf (D.mulVec ((auxChart_meet f g).mulVec v))
  have h2 := auxChart_meet_le hf hg v
  rw [one_mul] at h1 h2
  exact h1.trans ((hD _).trans (mul_le_mul_of_nonneg_left h2 hε))

variable {N : ℕ} [NeZero N]

/-- The number of steps from `x` to `y` on the torus, as a real number. -/
def auxChart_hop (x y : Site N) : ℝ :=
  (if y = x + (1, 0) then 1 else 0) + (if y = x - (1, 0) then 1 else 0) +
    (if y = x + (0, 1) then 1 else 0) + if y = x - (0, 1) then 1 else 0

private theorem auxChart_fieldMat (E : ℝ) (v : Site N → ℝ) (x y : Site N) :
    fieldMat E v x y = auxChart_hop x y + if x = y then v x - E else 0 := by
  have h : (hopping N x y).re = auxChart_hop x y := by
    simp only [hopping, Matrix.of_apply, auxChart_hop, Complex.add_re, apply_ite Complex.re,
      Complex.one_re, Complex.zero_re]
  simp only [fieldMat, Anderson2D.Sampling.torusHam, Matrix.sub_apply, Matrix.add_apply,
    Matrix.map_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  refine (congrArg (fun t => t + (if x = y then v x else 0) - E * if x = y then 1 else 0) h).trans
    ?_
  split_ifs <;> ring

omit [NeZero N] in
private theorem auxChart_hop_symm (x y : Site N) : auxChart_hop x y = auxChart_hop y x := by
  have e : ∀ x y s : Site N, (y = x + s) = (x = y - s) := fun x y s =>
    propext (by rw [eq_sub_iff_add_eq, eq_comm])
  simp only [auxChart_hop, e x y, e y x]
  ring

omit [NeZero N] in
private theorem auxChart_hop_at (a : Site N) (i k : ℤ) (z : Site N) :
    auxChart_hop (auxChart_at a i k) z =
      (if z = auxChart_at a (i + 1) k then 1 else 0) +
        (if z = auxChart_at a (i - 1) k then 1 else 0) +
      (if z = auxChart_at a i (k + 1) then 1 else 0) +
        if z = auxChart_at a i (k - 1) then 1 else 0 := by
  have e1 : auxChart_at a i k + (1, 0) = auxChart_at a (i + 1) k := by
    ext <;> simp [auxChart_at, add_assoc]
  have e2 : auxChart_at a i k - (1, 0) = auxChart_at a (i - 1) k := by
    ext <;> simp [auxChart_at, add_sub_assoc]
  have e3 : auxChart_at a i k + (0, 1) = auxChart_at a i (k + 1) := by
    ext <;> simp [auxChart_at, add_assoc]
  have e4 : auxChart_at a i k - (0, 1) = auxChart_at a i (k - 1) := by
    ext <;> simp [auxChart_at, add_sub_assoc]
  rw [auxChart_hop, e1, e2, e3, e4]

private theorem auxChart_dist_one (s t : ℤ) :
    |s| + |t| = 1 ↔ (s = 1 ∧ t = 0) ∨ (s = -1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨ (s = 0 ∧ t = -1) := by
  rcases abs_cases s with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rcases abs_cases t with ⟨ht, _⟩ | ⟨ht, _⟩ <;>
    rw [hs, ht] <;> omega

variable {n : ℕ}

/-- The block of `H - E` on a square is minus the pencil of the chart. -/
private theorem auxChart_block (hn : n + 2 ≤ N) (a : Site N) {M E : ℝ} {v : Site N → ℝ}
    {X : Sq n → ℝ} (hv : ∀ p, v (auxChart_site a p) = X p / Real.sqrt M) (p q : Sq n) :
    fieldMat E v (auxChart_site a p) (auxChart_site a q) = -(chartPencil M (4 - E) n X p q) := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have h3 := q.1.isLt
  have h4 := q.2.isLt
  have hinj : auxChart_site a p = auxChart_site a q ↔ p = q :=
    (auxChart_site_inj (by omega) a).eq_iff
  have hhop : auxChart_hop (auxChart_site a p) (auxChart_site a q) =
      if |(p.1.val : ℤ) - q.1.val| + |(p.2.val : ℤ) - q.2.val| = 1 then 1 else 0 := by
    have i1 := auxChart_at_inj a (i := q.1.val) (k := q.2.val) (i' := p.1.val + 1) (k' := p.2.val)
      (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    have i2 := auxChart_at_inj a (i := q.1.val) (k := q.2.val) (i' := p.1.val - 1) (k' := p.2.val)
      (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    have i3 := auxChart_at_inj a (i := q.1.val) (k := q.2.val) (i' := p.1.val) (k' := p.2.val + 1)
      (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    have i4 := auxChart_at_inj a (i := q.1.val) (k := q.2.val) (i' := p.1.val) (k' := p.2.val - 1)
      (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    unfold auxChart_site
    rw [auxChart_hop_at]
    simp only [i1, i2, i3, i4]
    simp only [auxChart_dist_one]
    split_ifs <;> first | omega | norm_num
  rw [auxChart_fieldMat, hhop, hv]
  simp only [hinj, chartPencil, dirKin, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply,
    RCLike.ofReal_real_eq_id, id_eq]
  by_cases h : p = q
  · subst h
    simp
    ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    split_ifs <;> simp

/-- The outer neighbour of a boundary index of the square with corner `a`. -/
def auxChart_exit (a : Site N) (e : Bd n) : Site N :=
  ![auxChart_at a (-1) e.2.val, auxChart_at a n e.2.val, auxChart_at a e.2.val (-1),
    auxChart_at a e.2.val n] e.1

omit [NeZero N] in
private theorem auxChart_exit_inj (hn : n + 2 ≤ N) (a : Site N) :
    Function.Injective (auxChart_exit (n := n) a) := by
  rintro ⟨k, p⟩ ⟨l, q⟩ h
  have hp := p.isLt
  have hq := q.isLt
  have key : k = l ∧ p.val = q.val := by
    fin_cases k <;> fin_cases l <;>
      simp only [auxChart_exit, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h <;>
      rw [auxChart_at_inj a (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)] at h <;>
      first | exact ⟨rfl, by omega⟩ | (exfalso; omega)
  exact Prod.ext key.1 (Fin.ext key.2)

omit [NeZero N] in
/-- The steps from a square to its outside are the boundary coupling `B_∂` followed by the map of
the boundary indices to their outer neighbours. -/
private theorem auxChart_coupling (a : Site N) {z : Site N}
    (hz : z ∉ Set.range (auxChart_site (n := n) a)) (p : Sq n) :
    auxChart_hop (auxChart_site a p) z =
      ∑ e, bdry ℝ n p e * if z = auxChart_exit a e then 1 else 0 := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have out : ∀ i k : ℕ, i < n → k < n → z ≠ auxChart_at a i k := fun i k hi hk h =>
    hz ⟨(⟨i, hi⟩, ⟨k, hk⟩), h.symm⟩
  have one : ∀ (P : Prop) [Decidable P] (r : Fin n) (F : Fin n → Site N),
      ∑ q : Fin n, ((if P ∧ r = q then 1 else 0) * if z = F q then 1 else 0 : ℝ) =
        if P ∧ z = F r then 1 else 0 := by
    intro P _ r F
    rw [Finset.sum_eq_single r]
    · by_cases hP : P <;> simp [hP]
    · intro q _ hq
      simp [Ne.symm hq]
    · exact fun h => absurd (Finset.mem_univ _) h
  have e0 : ∑ q : Fin n, bdry ℝ n p (0, q) * (if z = auxChart_exit a (0, q) then 1 else 0) =
      if p.1.val = 0 ∧ z = auxChart_at a (-1) p.2.val then 1 else 0 :=
    (Finset.sum_congr rfl fun q _ =>
      congrArg₂ (· * ·) (by simp [bdry]) rfl).trans
      (one (p.1.val = 0) p.2 fun q => auxChart_at a (-1) q.val)
  have e1 : ∑ q : Fin n, bdry ℝ n p (1, q) * (if z = auxChart_exit a (1, q) then 1 else 0) =
      if p.1.val + 1 = n ∧ z = auxChart_at a n p.2.val then 1 else 0 :=
    (Finset.sum_congr rfl fun q _ =>
      congrArg₂ (· * ·) (by simp [bdry]) rfl).trans
      (one (p.1.val + 1 = n) p.2 fun q => auxChart_at a n q.val)
  have e2 : ∑ q : Fin n, bdry ℝ n p (2, q) * (if z = auxChart_exit a (2, q) then 1 else 0) =
      if p.2.val = 0 ∧ z = auxChart_at a p.1.val (-1) then 1 else 0 :=
    (Finset.sum_congr rfl fun q _ =>
      congrArg₂ (· * ·) (by simp [bdry]) rfl).trans
      (one (p.2.val = 0) p.1 fun q => auxChart_at a q.val (-1))
  have e3 : ∑ q : Fin n, bdry ℝ n p (3, q) * (if z = auxChart_exit a (3, q) then 1 else 0) =
      if p.2.val + 1 = n ∧ z = auxChart_at a p.1.val n then 1 else 0 :=
    (Finset.sum_congr rfl fun q _ =>
      congrArg₂ (· * ·) (by simp [bdry]) rfl).trans
      (one (p.2.val + 1 = n) p.1 fun q => auxChart_at a q.val n)
  rw [Fintype.sum_prod_type, Fin.sum_univ_four, e0, e1, e2, e3, auxChart_site, auxChart_hop_at]
  have f0 : (z = auxChart_at a ((p.1.val : ℤ) - 1) p.2.val) ↔
      p.1.val = 0 ∧ z = auxChart_at a (-1) p.2.val := by
    by_cases h : p.1.val = 0
    · simp [h]
    · refine iff_of_false (fun h' => out (p.1.val - 1) p.2.val (by omega) h2 ?_) fun h' => h h'.1
      rwa [Nat.cast_sub (by omega)]
  have f1 : (z = auxChart_at a ((p.1.val : ℤ) + 1) p.2.val) ↔
      p.1.val + 1 = n ∧ z = auxChart_at a n p.2.val := by
    by_cases h : p.1.val + 1 = n
    · have h' : ((p.1.val : ℤ) + 1) = n := by omega
      simp [h, h']
    · refine iff_of_false (fun h' => out (p.1.val + 1) p.2.val (by omega) h2 ?_) fun h' => h h'.1
      rwa [Nat.cast_add, Nat.cast_one]
  have f2 : (z = auxChart_at a p.1.val ((p.2.val : ℤ) - 1)) ↔
      p.2.val = 0 ∧ z = auxChart_at a p.1.val (-1) := by
    by_cases h : p.2.val = 0
    · simp [h]
    · refine iff_of_false (fun h' => out p.1.val (p.2.val - 1) h1 (by omega) ?_) fun h' => h h'.1
      rwa [Nat.cast_sub (by omega)]
  have f3 : (z = auxChart_at a p.1.val ((p.2.val : ℤ) + 1)) ↔
      p.2.val + 1 = n ∧ z = auxChart_at a p.1.val n := by
    by_cases h : p.2.val + 1 = n
    · have h' : ((p.2.val : ℤ) + 1) = n := by omega
      simp [h, h']
    · refine iff_of_false (fun h' => out p.1.val (p.2.val + 1) h1 (by omega) ?_) fun h' => h h'.1
      rwa [Nat.cast_add, Nat.cast_one]
  simp only [f0, f1, f2, f3]
  ring

/-- The elimination of one square: the block is invertible with the pencil, and the Schur term is
minus that of the chart at the outer neighbours. -/
private theorem auxChart_schur (hn : n + 2 ≤ N) (a : Site N) {E : ℝ} {v : Site N → ℝ}
    {A : Matrix (Sq n) (Sq n) ℝ}
    (hA : ∀ p q, fieldMat E v (auxChart_site a p) (auxChart_site a q) = -(A p q))
    (hu : IsUnit A.det) {R : Set (Site N)} (hR : R = Set.range (auxChart_site (n := n) a)) :
    (∀ (_ : Fintype R) (_ : DecidableEq R), IsUnit (blockOf (fieldMat E v) R).det) ∧
      blockSchur (fieldMat E v) R =
        -((auxChart_meet (auxChart_exit (n := n) a) (Subtype.val : ↥Rᶜ → Site N)).transpose *
          schurS (bdry ℝ n) A * auxChart_meet (auxChart_exit a) Subtype.val) := by
  classical
  set F := fieldMat E v with hF
  have hmem : ∀ p : Sq n, auxChart_site a p ∈ R := fun p => hR ▸ ⟨p, rfl⟩
  have hbij : Function.Bijective fun p : Sq n => (⟨auxChart_site a p, hmem p⟩ : R) := by
    refine ⟨fun p q h => auxChart_site_inj (by omega) a (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := hR ▸ hx
    exact ⟨p, rfl⟩
  let e : Sq n ≃ R := Equiv.ofBijective _ hbij
  have hb : blockOf F R = (-A).submatrix e.symm e.symm := by
    ext x y
    obtain ⟨p, rfl⟩ := e.surjective x
    obtain ⟨q, rfl⟩ := e.surjective y
    rw [Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    exact hA p q
  have hu' : IsUnit (-A).det := by
    rw [Matrix.det_neg]
    exact (IsUnit.pow _ (isUnit_one.neg)).mul hu
  have hinv : ∀ (_ : Fintype R) (_ : DecidableEq R),
      IsUnit (blockOf F R).det ∧ (blockOf F R)⁻¹ = (-A⁻¹).submatrix e.symm e.symm := by
    intro I J
    rw [hb, Matrix.det_submatrix_equiv_self]
    refine ⟨hu', ?_⟩
    rw [Matrix.inv_submatrix_equiv]
    refine congrArg (fun B : Matrix (Sq n) (Sq n) ℝ => B.submatrix e.symm e.symm) ?_
    refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ hu]
  refine ⟨fun I J => (hinv I J).1, ?_⟩
  set G := auxChart_meet (auxChart_exit (n := n) a) (Subtype.val : ↥Rᶜ → Site N) with hG
  have hout : ∀ (p : Sq n) (z : ↥Rᶜ), F (auxChart_site a p) z = (bdry ℝ n * G) p z := by
    intro p z
    have hne : auxChart_site a p ≠ z := fun h => z.property (h ▸ hmem p)
    rw [hF, auxChart_fieldMat, ite_eq_right hne, add_zero, auxChart_coupling a (hR ▸ z.property),
      Matrix.mul_apply]
    rfl
  have hin : ∀ (p : Sq n) (z : ↥Rᶜ), F z (auxChart_site a p) = (bdry ℝ n * G) p z := by
    intro p z
    have hne : auxChart_site a p ≠ z := fun h => z.property (h ▸ hmem p)
    rw [← hout, hF, auxChart_fieldMat, auxChart_fieldMat, ite_eq_right hne, ite_eq_right hne.symm,
      auxChart_hop_symm]
  have g1 : F.submatrix (Subtype.val : ↥Rᶜ → _) (Subtype.val : R → _) =
      (bdry ℝ n * G).transpose.submatrix id e.symm := by
    ext z x
    obtain ⟨p, rfl⟩ := e.surjective x
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, e.symm_apply_apply]
    exact hin p z
  have g2 : F.submatrix (Subtype.val : R → _) (Subtype.val : ↥Rᶜ → _) =
      (bdry ℝ n * G).submatrix e.symm id := by
    ext x z
    obtain ⟨p, rfl⟩ := e.surjective x
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, e.symm_apply_apply]
    exact hout p z
  rw [blockSchur, (hinv _ _).2, g1, g2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, schurS, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

private theorem auxChart_opLe_neg {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {t : ℝ}
    (h : OpLe A t) : OpLe (-A) t := by
  intro v
  refine le_of_eq_of_le ?_ (h v)
  simp only [vlen, Matrix.neg_mulVec, Pi.neg_apply, norm_neg]

/-- (29.9) [eq:P34] for one square on the torus. -/
private theorem auxChart_close (hn : n + 2 ≤ N) (a : Site N) {E ε : ℝ} (hε : 0 ≤ ε)
    {v v' : Site N → ℝ} {A A' : Matrix (Sq n) (Sq n) ℝ}
    (hA : ∀ p q, fieldMat E v (auxChart_site a p) (auxChart_site a q) = -(A p q))
    (hA' : ∀ p q, fieldMat E v' (auxChart_site a p) (auxChart_site a q) = -(A' p q))
    (hu : IsUnit A.det) (hu' : IsUnit A'.det)
    (h : OpLe (schurS (bdry ℝ n) A - schurS (bdry ℝ n) A') ε) {R : Set (Site N)}
    (hR : R = Set.range (auxChart_site (n := n) a)) :
    SchurClose R ε (fieldMat E v) (fieldMat E v') := by
  classical
  obtain ⟨h1, h2⟩ := auxChart_schur hn a hA hu hR
  obtain ⟨h3, h4⟩ := auxChart_schur hn a hA' hu' hR
  refine ⟨h1 _ _, h3 _ _, ?_⟩
  rw [h2, h4, neg_sub_neg, ← neg_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact auxChart_opLe_neg
    (auxChart_sandwich (auxChart_exit_inj hn a) Subtype.val_injective hε h)

/-! ### Several squares on the torus, §51.2 [sub:screen-2] -/

omit [NeZero N] in
private theorem auxChart_dist_self (x : Site N) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

omit [NeZero N] in
private theorem auxChart_step (x s : Site N) (h1 : s.1.val ≤ 1) (h2 : s.2.val ≤ 1) :
    torusDist x (x + s) ≤ 1 ∧ torusDist x (x - s) ≤ 1 := by
  constructor
  · refine max_le ((min_le_right _ _).trans ?_) ((min_le_right _ _).trans ?_)
    · rwa [Prod.fst_add, add_sub_cancel_left]
    · rwa [Prod.snd_add, add_sub_cancel_left]
  · refine max_le ((min_le_left _ _).trans ?_) ((min_le_left _ _).trans ?_)
    · rwa [Prod.fst_sub, sub_sub_cancel]
    · rwa [Prod.snd_sub, sub_sub_cancel]

private theorem auxChart_far {E : ℝ} {v : Site N → ℝ} {x y : Site N} (h : 2 ≤ torusDist x y) :
    x ≠ y ∧ fieldMat E v x y = 0 ∧ fieldMat E v y x = 0 := by
  have hne : x ≠ y := by
    rintro rfl
    rw [auxChart_dist_self] at h
    omega
  have v1 : (1 : ZMod N).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have v0 : (0 : ZMod N).val ≤ 1 := by simp
  have s1 := auxChart_step x (1, 0) v1 v0
  have s2 := auxChart_step x (0, 1) v0 v1
  have hz : auxChart_hop x y = 0 := by
    have n1 : y ≠ x + (1, 0) := by rintro rfl; omega
    have n2 : y ≠ x - (1, 0) := by rintro rfl; omega
    have n3 : y ≠ x + (0, 1) := by rintro rfl; omega
    have n4 : y ≠ x - (0, 1) := by rintro rfl; omega
    simp [auxChart_hop, n1, n2, n3, n4]
  refine ⟨hne, ?_, ?_⟩
  · rw [auxChart_fieldMat, hz, ite_eq_right hne, add_zero]
  · rw [auxChart_fieldMat, auxChart_hop_symm, hz, ite_eq_right hne.symm, add_zero]

private theorem auxChart_opLe_mono {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {s t : ℝ} (h : OpLe A s) (hst : s ≤ t) : OpLe A t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right hst (auxChart_vlen_nonneg _))

private theorem auxChart_close_empty {S : Set (Site N)} (hS : ∀ x, x ∉ S) {ε : ℝ} (hε : 0 ≤ ε)
    (A A' : Matrix (Site N) (Site N) ℝ) : SchurClose S ε A A' := by
  classical
  have : IsEmpty S := ⟨fun x => hS x x.property⟩
  have hdet : ∀ (B : Matrix (Site N) (Site N) ℝ) (_ : Fintype S) (_ : DecidableEq S),
      IsUnit (blockOf B S).det := fun B _ _ => by
    rw [Matrix.det_isEmpty]
    exact isUnit_one
  have h0 : ∀ B : Matrix (Site N) (Site N) ℝ, blockSchur B S = 0 := by
    intro B
    ext x y
    rw [blockSchur, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun s _ => (hS s s.property).elim
  refine ⟨hdet _ _ _, hdet _ _ _, ?_⟩
  rw [h0, h0, sub_zero]
  intro w
  rw [Matrix.zero_mulVec]
  refine le_of_eq_of_le ?_ (mul_nonneg hε (Real.sqrt_nonneg _))
  simp [vlen]

/-- (29.9) [eq:P34] for sets of sites without steps between them. -/
private theorem auxChart_close_union {κ : Type*} [Fintype κ] {S : κ → Set (Site N)} {ε : ℝ}
    {A A' : Matrix (Site N) (Site N) ℝ}
    (hA : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j,
      x ≠ y ∧ A x y = 0 ∧ A y x = 0 ∧ A' x y = 0 ∧ A' y x = 0)
    (h : ∀ j, SchurClose (S j) ε A A') :
    SchurClose (⋃ j, S j) (Fintype.card κ * ε) A A' := by
  classical
  have key : ∀ F : Finset κ, SchurClose (⋃ j ∈ F, S j) (F.card * ε) A A' := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact auxChart_close_empty (by simp) (by simp) A A'
    | insert a F ha ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
      have h1 := schur_union (S₁ := S a) (S₂ := ⋃ j ∈ F, S j) (fun x hx y hy => ?_) (h a) ih
      · rw [show ((F.card + 1 : ℕ) : ℝ) * ε = ε + F.card * ε by push_cast; ring]
        exact h1
      · obtain ⟨j, hj, hy⟩ := Set.mem_iUnion₂.1 hy
        exact hA a j (fun e => ha (e ▸ hj)) x hx y hy
  simpa using key Finset.univ

/-- The comparison (29.9) [eq:P34] at the pins of all squares: a field `Z` with values `Y j` on
the square `j`, against the literal shifts `t j` at the central sites. -/
private theorem auxChart_exterior {κ : Type*} [Fintype κ] {a : κ → Site N} (hn : κ → n + 2 ≤ N)
    (hsep : ∀ i j, i ≠ j → ∀ p q, 2 ≤ torusDist (auxChart_site (n := n) (a i) p)
      (auxChart_site (n := n) (a j) q)) (o : Sq n) {M E ε : ℝ} (hε : 0 ≤ ε)
    {X Z : Site N → ℝ} {t : κ → ℝ} {Y : κ → Sq n → ℝ}
    (hZ : ∀ j p, Z (auxChart_site (a j) p) = Y j p)
    (h : ∀ j, IsUnit (chartPencil M (4 - E) n (Y j)).det ∧
      IsUnit (chartPencil M (4 - E) n (X ∘ auxChart_site (a j)) + -t j • pointProj ℝ o).det ∧
      OpLe (schurS (bdry ℝ n) (chartPencil M (4 - E) n (Y j)) - schurS (bdry ℝ n)
        (chartPencil M (4 - E) n (X ∘ auxChart_site (a j)) + -t j • pointProj ℝ o)) ε) :
    SchurClose (⋃ j, Set.range (auxChart_site (n := n) (a j))) (Fintype.card κ * ε)
      (fieldMat E fun x => Z x / Real.sqrt M)
      (fieldMat E (shiftPot M X (fun j => auxChart_site (a j) o) t)) := by
  classical
  refine auxChart_close_union (fun i j hij x hx y hy => ?_) fun j => ?_
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    have h1 := hsep i j hij p q
    exact ⟨(auxChart_far (E := E) (v := X) h1).1, (auxChart_far h1).2.1, (auxChart_far h1).2.2,
      (auxChart_far h1).2.1, (auxChart_far h1).2.2⟩
  · obtain ⟨h1, h2, h3⟩ := h j
    refine auxChart_close (hn j) (a j) hε
      (fun p q => auxChart_block (hn j) (a j) (fun p => by rw [hZ]) p q) (fun p q => ?_)
      h1 h2 h3 rfl
    have hpos : ∀ i, auxChart_site (a i) o = auxChart_site (a j) p ↔ i = j ∧ o = p := by
      intro i
      constructor
      · intro e
        have hij : i = j := by
          by_contra hij
          have := hsep i j hij o p
          rw [e, auxChart_dist_self] at this
          omega
        subst hij
        exact ⟨rfl, auxChart_site_inj (by have := hn i; omega) _ e⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    have hv : shiftPot M X (fun j => auxChart_site (a j) o) t (auxChart_site (a j) p) =
        X (auxChart_site (a j) p) / Real.sqrt M + if o = p then t j else 0 := by
      unfold shiftPot
      refine congrArg (fun s => X (auxChart_site (a j) p) / Real.sqrt M + s) ?_
      rw [Finset.sum_eq_single j]
      · simp only [hpos, true_and]
      · intro i _ hi
        exact ite_eq_right fun e => hi ((hpos i).1 e).1
      · exact fun h => absurd (Finset.mem_univ _) h
    have hb := auxChart_block (hn j) (a j) (M := M) (E := E) (v := fun x => X x / Real.sqrt M)
      (X := X ∘ auxChart_site (a j)) (fun p => rfl) p q
    have hinj : auxChart_site (a j) p = auxChart_site (a j) q ↔ p = q :=
      (auxChart_site_inj (by have := hn j; omega) _).eq_iff
    rw [auxChart_fieldMat] at hb ⊢
    rw [hv, Matrix.add_apply, neg_add, ← hb]
    simp only [hinj, pointProj, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      by_cases hp : o = p
      · simp [hp]; ring
      · simp [hp]
    · have : ¬ (o = p ∧ o = q) := fun h => hpq (h.1.symm.trans h.2)
      simp [hpq, this]

/-! ### Gaussian vectors seen at some of the coordinates -/

private theorem auxChart_std (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

section Laws

attribute [local instance] auxChart_std

variable {α V : Type*}

private theorem auxChart_extend_meas {Ω : Type*} [MeasurableSpace Ω] {e : α → V}
    (he : Function.Injective e) {g : Ω → α → ℝ} {x : Ω → V → ℝ} (hg : Measurable g)
    (hx : Measurable x) : Measurable fun w => Function.extend e (g w) (x w) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := hi
    simp only [he.extend_apply]
    exact (measurable_pi_apply p).comp hg
  · simp only [Function.extend_apply' _ _ _ hi]
    exact (measurable_pi_apply i).comp hx

variable [Fintype α] [Fintype V]

/-- Drawing some of the coordinates again does not change the Gaussian law. -/
private theorem auxChart_resample {e : α → V} (he : Function.Injective e) :
    MeasurePreserving (fun p : (α → ℝ) × (V → ℝ) => Function.extend e p.1 p.2)
      ((stdGauss α).prod (stdGauss V)) (stdGauss V) := by
  classical
  refine ⟨auxChart_extend_meas he measurable_fst measurable_snd, ?_⟩
  refine (Measure.pi_eq fun B hB => ?_).symm
  rw [Measure.map_apply (auxChart_extend_meas he measurable_fst measurable_snd)
    (MeasurableSet.univ_pi hB)]
  have hset : (fun p : (α → ℝ) × (V → ℝ) => Function.extend e p.1 p.2) ⁻¹' Set.univ.pi B =
      (Set.univ.pi fun p => B (e p)) ×ˢ
        (Set.univ.pi fun i => if ∃ p, e p = i then Set.univ else B i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => by simpa only [he.extend_apply] using h (e a), fun i => ?_⟩
      split_ifs with hi
      · trivial
      · simpa only [Function.extend_apply' _ _ _ hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : ∃ p, e p = i
      · obtain ⟨a, rfl⟩ := hi
        rw [he.extend_apply]
        exact h1 a
      · rw [Function.extend_apply' _ _ _ hi]
        have := h2 i
        rwa [ite_eq_right hi] at this
  rw [hset, Measure.prod_prod]
  unfold stdGauss
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i => ∃ p, e p = i) fun i => ProbabilityTheory.gaussianReal 0 1 (B i)]
  refine congrArg₂ (· * ·) ?_ ?_
  · have : (Finset.univ.filter fun i => ∃ p, e p = i) = Finset.univ.image e := by
      ext i; simp
    rw [this, Finset.prod_image fun a _ b _ h => he h]
  · rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : ∃ p, e p = i
    · rw [ite_eq_left hi, ite_eq_right (not_not.2 hi), measure_univ]
    · rw [ite_eq_right hi, ite_eq_left hi]

private theorem auxChart_marginal {e : α → V} (he : Function.Injective e) :
    MeasurePreserving (fun x : V → ℝ => x ∘ e) (stdGauss V) (stdGauss α) := by
  have hm : Measurable fun x : V → ℝ => x ∘ e :=
    Measurable.of_eval fun p => measurable_pi_apply (e p)
  refine ⟨hm, ?_⟩
  have h := auxChart_resample he
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  have : ((fun x : V → ℝ => x ∘ e) ∘ fun p : (α → ℝ) × (V → ℝ) => Function.extend e p.1 p.2) =
      Prod.fst := by
    funext p a
    exact he.extend_apply _ _ a
  rw [this]
  exact (measurePreserving_fst (μ := stdGauss α) (ν := stdGauss V)).map_eq

/-- An integral over a condition on some of the coordinates: first over these, then over all. -/
private theorem auxChart_slice {e : α → V} (he : Function.Injective e) {D : Set (α → ℝ)}
    (hD : MeasurableSet D) {f : (V → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in {x : V → ℝ | x ∘ e ∈ D}, f x ∂stdGauss V =
      ∫⁻ x, ∫⁻ g in D, f (Function.extend e g x) ∂stdGauss α ∂stdGauss V := by
  have hmp := auxChart_resample (V := V) he
  have hD' : MeasurableSet {x : V → ℝ | x ∘ e ∈ D} := (auxChart_marginal he).measurable hD
  have hF := hf.indicator hD'
  have hF' : Measurable fun p : (α → ℝ) × (V → ℝ) =>
      {x : V → ℝ | x ∘ e ∈ D}.indicator f (Function.extend e p.1 p.2) := hF.comp hmp.measurable
  rw [← lintegral_indicator hD', ← hmp.lintegral_comp hF, lintegral_prod_symm _ hF'.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_indicator hD]
  refine lintegral_congr fun g => ?_
  have e1 : Function.extend e g x ∘ e = g := funext fun a => he.extend_apply g x a
  by_cases hg : g ∈ D
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem]
    rwa [Set.mem_ofPred_eq, e1]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem]
    rwa [Set.mem_ofPred_eq, e1]

/-! ### The two comparisons for maps of the field, §51.2 [sub:screen-2] -/

/-- The image of the Gaussian law on `D` under `θ` is at most `c` times the Gaussian law, and at
least `1/c` times the Gaussian law on `Rt`, written with test functions. -/
def auxChart_Two (c : ℝ≥0∞) (D Rt : Set (V → ℝ)) (θ : (V → ℝ) → V → ℝ) : Prop :=
  ∀ f : (V → ℝ) → ℝ≥0∞, Measurable f →
    ∫⁻ x in D, f (θ x) ∂stdGauss V ≤ c * ∫⁻ x, f x ∂stdGauss V ∧
    ∫⁻ x in Rt, f x ∂stdGauss V ≤ c * ∫⁻ x in D, f (θ x) ∂stdGauss V

/-- The two comparisons from the change of variables with log Jacobian at most `k`. -/
private theorem auxChart_two_of_density {θ : (V → ℝ) → V → ℝ} (hθ : Measurable θ)
    {D Rt : Set (V → ℝ)} (hD : MeasurableSet D) {J : (V → ℝ) → ℝ} {k : ℝ}
    (hk : ∀ X ∈ D, |J X| ≤ k)
    (hd : ∀ A ⊆ D, MeasurableSet A →
      stdGauss V (θ '' A) = ∫⁻ X in A, ENNReal.ofReal (Real.exp (J X)) ∂stdGauss V)
    (hcov : ∀ X ∈ Rt, ∃ X' ∈ D, θ X' = X) :
    auxChart_Two (ENNReal.ofReal (Real.exp k)) D Rt θ := by
  set γ := stdGauss V with hγ
  set c := ENNReal.ofReal (Real.exp k) with hc
  have low : ∀ A ⊆ D, MeasurableSet A → γ A ≤ c * γ (θ '' A) := by
    intro A hA hAm
    have h1 : ∫⁻ _ in A, ENNReal.ofReal (Real.exp (-k)) ∂γ ≤ γ (θ '' A) := by
      rw [hd A hA hAm]
      refine setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      linarith [neg_abs_le (J x), hk x (hA hx)]
    rw [setLIntegral_const] at h1
    calc γ A = c * (ENNReal.ofReal (Real.exp (-k)) * γ A) := by
          rw [← mul_assoc, hc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_right h1 _
  have up : ∀ A ⊆ D, MeasurableSet A → γ (θ '' A) ≤ c * γ A := by
    intro A hA hAm
    rw [hd A hA hAm, ← setLIntegral_const]
    refine setLIntegral_mono' hAm fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    linarith [le_abs_self (J x), hk x (hA hx)]
  have m1 : (γ.restrict D).map θ ≤ c • γ := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply hθ hB, Measure.restrict_apply (hθ hB), smul_apply, smul_eq_mul]
    refine (low _ Set.inter_subset_right ((hθ hB).inter hD)).trans (mul_le_mul_right ?_ _)
    refine measure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  have m2 : γ.restrict Rt ≤ c • (γ.restrict D).map θ := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply hθ hB, Measure.restrict_apply (hθ hB),
      Measure.restrict_apply hB]
    refine le_trans (measure_mono ?_) (up _ Set.inter_subset_right ((hθ hB).inter hD))
    rintro x ⟨hx, hx'⟩
    obtain ⟨X, hX, rfl⟩ := hcov x hx'
    exact ⟨X, ⟨hx, hX⟩, rfl⟩
  intro f hf
  have h1 := lintegral_mono' m1 (le_refl f)
  have h2 := lintegral_mono' m2 (le_refl f)
  rw [lintegral_map hf hθ, lintegral_smul_measure, smul_eq_mul] at h1
  rw [lintegral_smul_measure, lintegral_map hf hθ, smul_eq_mul] at h2
  exact ⟨h1, h2⟩

/-- The two comparisons for a map of some of the coordinates. -/
private theorem auxChart_two_extend {e : α → V} (he : Function.Injective e)
    {θ : (α → ℝ) → α → ℝ} (hθ : Measurable θ) {D Rt : Set (α → ℝ)} (hD : MeasurableSet D)
    (hRt : MeasurableSet Rt) {c : ℝ≥0∞} (hc : c ≠ ∞) (h : auxChart_Two c D Rt θ) :
    auxChart_Two c {x : V → ℝ | x ∘ e ∈ D} {x | x ∘ e ∈ Rt}
      fun x => Function.extend e (θ (x ∘ e)) x := by
  intro f hf
  have hce : Measurable fun x : V → ℝ => x ∘ e := (auxChart_marginal he).measurable
  have hG : Measurable fun x : V → ℝ => f (Function.extend e (θ (x ∘ e)) x) :=
    hf.comp (auxChart_extend_meas he (hθ.comp hce) measurable_id)
  have hfx : ∀ x : V → ℝ, Measurable fun g : α → ℝ => f (Function.extend e g x) := fun x =>
    hf.comp (auxChart_extend_meas he measurable_id measurable_const)
  have e2 : ∀ (g : α → ℝ) (x : V → ℝ),
      Function.extend e (θ (Function.extend e g x ∘ e)) (Function.extend e g x) =
        Function.extend e (θ g) x := by
    intro g x
    have e1 : Function.extend e g x ∘ e = g := funext fun a => he.extend_apply g x a
    rw [e1]
    funext i
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply, he.extend_apply]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
        Function.extend_apply' _ _ _ hi]
  have hall := auxChart_slice he MeasurableSet.univ hf
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] at hall
  rw [auxChart_slice he hD hG, auxChart_slice he hRt hf, hall, ← lintegral_const_mul' _ _ hc,
    ← lintegral_const_mul' _ _ hc]
  simp only [e2]
  exact ⟨lintegral_mono fun x => (h _ (hfx x)).1, lintegral_mono fun x => (h _ (hfx x)).2⟩

/-- The two comparisons for maps on disjoint sets of coordinates, applied together. -/
private theorem auxChart_two_joint {κ : Type*} [Fintype κ] {e : κ → α → V}
    (he : Function.Injective fun p : κ × α => e p.1 p.2) {θ : κ → (α → ℝ) → α → ℝ}
    (hθ : ∀ j, Measurable (θ j)) {D Rt : κ → Set (α → ℝ)} (hD : ∀ j, MeasurableSet (D j))
    (hRt : ∀ j, MeasurableSet (Rt j)) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ j, auxChart_Two c (D j) (Rt j) (θ j)) :
    auxChart_Two (c ^ Fintype.card κ) {x : V → ℝ | ∀ j, x ∘ e j ∈ D j}
      {x | ∀ j, x ∘ e j ∈ Rt j} fun x => Function.extend (fun p : κ × α => e p.1 p.2)
        (fun p => θ p.1 (x ∘ e p.1) p.2) x := by
  classical
  have he1 : ∀ j, Function.Injective (e j) := fun j p q hpq =>
    congrArg Prod.snd (he (a₁ := (j, p)) (a₂ := (j, q)) hpq)
  have he2 : ∀ {i j p q}, e i p = e j q → i = j := fun {i j p q} hpq =>
    congrArg Prod.fst (he (a₁ := (i, p)) (a₂ := (j, q)) hpq)
  have hme : ∀ j, Measurable fun x : V → ℝ => x ∘ e j := fun j =>
    (auxChart_marginal (he1 j)).measurable
  have key : ∀ F : Finset κ, ∃ G : (V → ℝ) → V → ℝ, Measurable G ∧
      (∀ x v, (∀ j ∈ F, ∀ p, e j p ≠ v) → G x v = x v) ∧
      (∀ x, ∀ j ∈ F, ∀ p, G x (e j p) = θ j (x ∘ e j) p) ∧
      auxChart_Two (c ^ F.card) {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ D j}
        {x | ∀ j ∈ F, x ∘ e j ∈ Rt j} G := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨id, measurable_id, fun _ _ _ => rfl, by simp, fun f _ => ?_⟩
      simp
    | insert a F ha ih =>
      obtain ⟨G, hG, g1, g2, g3⟩ := ih
      have hT : Measurable fun x : V → ℝ => Function.extend (e a) (θ a (x ∘ e a)) x :=
        auxChart_extend_meas (he1 a) ((hθ a).comp (hme a)) measurable_id
      have g4 := auxChart_two_extend (V := V) (he1 a) (hθ a) (hD a) (hRt a) hc (h a)
      have hGa : ∀ x, G x ∘ e a = x ∘ e a := fun x => funext fun p =>
        g1 x _ fun j hj q hq => ha (he2 hq ▸ hj)
      have hTj : ∀ x, ∀ j ∈ F, Function.extend (e a) (θ a (x ∘ e a)) x ∘ e j = x ∘ e j :=
        fun x j hj => funext fun p => Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
          ha (he2 hq ▸ hj)
      have mDa : MeasurableSet {x : V → ℝ | x ∘ e a ∈ D a} := hme a (hD a)
      have mRa : MeasurableSet {x : V → ℝ | x ∘ e a ∈ Rt a} := hme a (hRt a)
      have mDF : MeasurableSet {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ D j} := by
        have : {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ D j} = ⋂ j ∈ F, {x | x ∘ e j ∈ D j} := by
          ext x; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun j _ => hme j (hD j)
      have mRF : MeasurableSet {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ Rt j} := by
        have : {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ Rt j} = ⋂ j ∈ F, {x | x ∘ e j ∈ Rt j} := by
          ext x; simp
        rw [this]
        exact Finset.measurableSet_biInter _ fun j _ => hme j (hRt j)
      have sD : {x : V → ℝ | ∀ j ∈ insert a F, x ∘ e j ∈ D j} =
          {x | x ∘ e a ∈ D a} ∩ {x | ∀ j ∈ F, x ∘ e j ∈ D j} := by
        ext x; simp
      have sR : {x : V → ℝ | ∀ j ∈ insert a F, x ∘ e j ∈ Rt j} =
          {x | ∀ j ∈ F, x ∘ e j ∈ Rt j} ∩ {x | x ∘ e a ∈ Rt a} := by
        ext x; simp [and_comm]
      refine ⟨fun x => Function.extend (e a) (θ a (G x ∘ e a)) (G x), hT.comp hG, ?_, ?_, ?_⟩
      · intro x v hv
        have h1 : ¬ ∃ p, e a p = v := fun ⟨p, hp⟩ => hv a (Finset.mem_insert_self _ _) p hp
        refine (Function.extend_apply' _ _ _ h1).trans (g1 x v fun j hj => ?_)
        exact hv j (Finset.mem_insert_of_mem hj)
      · intro x j hj p
        rcases Finset.mem_insert.1 hj with rfl | hj
        · refine ((he1 _).extend_apply _ _ p).trans ?_
          rw [hGa]
        · exact (congrFun (hTj (G x) j hj) p).trans (g2 x j hj p)
      · intro f hf
        have hfT : Measurable fun x : V → ℝ => f (Function.extend (e a) (θ a (x ∘ e a)) x) :=
          hf.comp hT
        have i1 : ∀ F' : (V → ℝ) → ℝ≥0∞, ∫⁻ x in {x : V → ℝ | ∀ j ∈ insert a F, x ∘ e j ∈ D j},
            F' x ∂stdGauss V = ∫⁻ x in {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ D j},
              ({x : V → ℝ | x ∘ e a ∈ D a}.indicator F' x) ∂stdGauss V := by
          intro F'
          rw [sD, ← Measure.restrict_restrict mDa, lintegral_indicator mDa]
        have i2 : ∀ x, {x : V → ℝ | x ∘ e a ∈ D a}.indicator
            (fun x => f (Function.extend (e a) (θ a (G x ∘ e a)) (G x))) x =
            {x : V → ℝ | x ∘ e a ∈ D a}.indicator
              (fun x => f (Function.extend (e a) (θ a (x ∘ e a)) x)) (G x) := by
          intro x
          by_cases hx : x ∘ e a ∈ D a
          · rw [Set.indicator_of_mem (show x ∈ {x : V → ℝ | x ∘ e a ∈ D a} from hx),
              Set.indicator_of_mem]
            rwa [Set.mem_ofPred_eq, hGa]
          · rw [Set.indicator_of_notMem (show x ∉ {x : V → ℝ | x ∘ e a ∈ D a} from hx),
              Set.indicator_of_notMem]
            rwa [Set.mem_ofPred_eq, hGa]
        have hk := g3 _ (hfT.indicator mDa)
        rw [lintegral_indicator mDa] at hk
        rw [i1]
        simp only [i2]
        rw [Finset.card_insert_of_notMem ha, pow_succ]
        constructor
        · calc _ ≤ _ := hk.1
            _ ≤ c ^ F.card * (c * ∫⁻ x, f x ∂stdGauss V) := mul_le_mul_right (g4 f hf).1 _
            _ = _ := (mul_assoc _ _ _).symm
        · have j1 : ∫⁻ x in {x : V → ℝ | ∀ j ∈ insert a F, x ∘ e j ∈ Rt j}, f x ∂stdGauss V =
              ∫⁻ x in {x : V → ℝ | x ∘ e a ∈ Rt a},
                ({x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ Rt j}.indicator f x) ∂stdGauss V := by
            rw [sR, ← Measure.restrict_restrict mRF, lintegral_indicator mRF]
          have j2 : ∀ x, {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ Rt j}.indicator f
              (Function.extend (e a) (θ a (x ∘ e a)) x) =
              {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ Rt j}.indicator
                (fun x => f (Function.extend (e a) (θ a (x ∘ e a)) x)) x := by
            intro x
            have hiff : (∀ j ∈ F, Function.extend (e a) (θ a (x ∘ e a)) x ∘ e j ∈ Rt j) ↔
                ∀ j ∈ F, x ∘ e j ∈ Rt j :=
              forall₂_congr fun j hj => by rw [hTj x j hj]
            by_cases hx : ∀ j ∈ F, x ∘ e j ∈ Rt j
            · rw [Set.indicator_of_mem (hiff.2 hx), Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem (fun h => hx (hiff.1 h)),
                Set.indicator_of_notMem (show x ∉ {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ Rt j} from hx)]
          have j3 : ∫⁻ x in {x : V → ℝ | x ∘ e a ∈ D a},
              {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ Rt j}.indicator
                (fun x => f (Function.extend (e a) (θ a (x ∘ e a)) x)) x ∂stdGauss V =
              ∫⁻ x in {x : V → ℝ | ∀ j ∈ F, x ∘ e j ∈ Rt j}, {x : V → ℝ | x ∘ e a ∈ D a}.indicator
                (fun x => f (Function.extend (e a) (θ a (x ∘ e a)) x)) x ∂stdGauss V := by
            rw [lintegral_indicator mRF, lintegral_indicator mDa, Measure.restrict_restrict mRF,
              Measure.restrict_restrict mDa, Set.inter_comm]
          have h1 := (g4 _ (hf.indicator mRF)).2
          simp only [j2] at h1
          rw [j3] at h1
          rw [j1]
          calc _ ≤ _ := h1
            _ ≤ c * (c ^ F.card * _) := mul_le_mul_right hk.2 _
            _ = _ := by rw [← mul_assoc, mul_comm c]
  obtain ⟨G, -, g1, g2, g3⟩ := key Finset.univ
  have hG : G = fun x => Function.extend (fun p : κ × α => e p.1 p.2)
      (fun p => θ p.1 (x ∘ e p.1) p.2) x := by
    funext x v
    by_cases hv : ∃ p : κ × α, e p.1 p.2 = v
    · obtain ⟨p, rfl⟩ := hv
      exact (g2 x p.1 (Finset.mem_univ _) p.2).trans
        (he.extend_apply (fun p : κ × α => θ p.1 (x ∘ e p.1) p.2) x p).symm
    · rw [Function.extend_apply' _ _ _ hv]
      exact g1 x v fun j _ p hp => hv ⟨(j, p), hp⟩
  rw [← hG]
  simpa using g3

/-! ### The labels: a choice in each cell and the sketches, §51.2 [sub:screen-2] -/

private theorem auxChart_meas_split {Ω S β : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace β] [Countable S] [MeasurableSingletonClass S] {σ : Ω → S} (hσ : Measurable σ)
    {f : Ω → β} (hf : ∀ s, ∃ g : Ω → β, Measurable g ∧ ∀ ω, σ ω = s → f ω = g ω) :
    Measurable f := by
  choose g hg hfg using hf
  intro B hB
  have : f ⁻¹' B = ⋃ s, σ ⁻¹' {s} ∩ g s ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · exact fun h => ⟨σ ω, rfl, by rwa [← hfg _ ω rfl]⟩
    · rintro ⟨s, h1, h2⟩
      rwa [hfg s ω h1]
  rw [this]
  exact MeasurableSet.iUnion fun s => (hσ (measurableSet_singleton s)).inter (hg s hB)

variable {κ Υ : Type*} {m : ℕ}

/-- The uniform law of the choice of one of `m` candidates in each cell. -/
def auxChart_unif (κ : Type*) (m : ℕ) : Measure (κ → Fin m) :=
  (Nat.card (κ → Fin m) : ℝ≥0∞)⁻¹ • Measure.count

private theorem auxChart_unif_lintegral [Finite κ] [Fintype (κ → Fin m)]
    (g : (κ → Fin m) → ℝ≥0∞) : ∫⁻ s, g s ∂auxChart_unif κ m =
      (Fintype.card (κ → Fin m) : ℝ≥0∞)⁻¹ * ∑ s, g s := by
  rw [auxChart_unif, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
    Nat.card_eq_fintype_card]

private theorem auxChart_unif_prob [Finite κ] [NeZero m] :
    IsProbabilityMeasure (auxChart_unif κ m) := by
  have := Fintype.ofFinite (κ → Fin m)
  refine ⟨?_⟩
  have h := auxChart_unif_lintegral (κ := κ) (m := m) fun _ => 1
  rw [lintegral_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [h]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

variable [MeasurableSpace Υ]

/-- The law of the sketches of all candidates in all cells. -/
def auxChart_sketch (κ : Type*) [Fintype κ] (m : ℕ) (μ : Measure Υ) :
    Measure (κ → Fin m → Υ) := Measure.pi fun _ => Measure.pi fun _ => μ

/-- The prior law of the labels. -/
def auxChart_prior (κ : Type*) [Fintype κ] (m : ℕ) (μ : Measure Υ) :
    Measure ((κ → Fin m) × (κ → Fin m → Υ)) := (auxChart_unif κ m).prod (auxChart_sketch κ m μ)

/-- The field in the chosen square of the cell `j`, with its sketch. -/
def auxChart_loc (e : κ → Fin m → α → V) (j : κ)
    (q : ((κ → Fin m) × (κ → Fin m → Υ)) × (V → ℝ)) : (α → ℝ) × Υ :=
  (q.2 ∘ e j (q.1.1 j), q.1.2 j (q.1.1 j))

/-- The maps `θ j` in the chosen squares, and the identity elsewhere. -/
def auxChart_map (e : κ → Fin m → α → V) (θ : κ → (α → ℝ) × Υ → α → ℝ)
    (q : ((κ → Fin m) × (κ → Fin m → Υ)) × (V → ℝ)) : V → ℝ :=
  Function.extend (fun p : κ × α => e p.1 (q.1.1 p.1) p.2)
    (fun p => θ p.1 (auxChart_loc e p.1 q) p.2) q.2

/-- The labels and fields in the set `D` at all chosen squares. -/
def auxChart_all (e : κ → Fin m → α → V) (D : Set ((α → ℝ) × Υ)) :
    Set (((κ → Fin m) × (κ → Fin m → Υ)) × (V → ℝ)) := {q | ∀ j, auxChart_loc e j q ∈ D}

omit [Fintype α] [Fintype V] in
private theorem auxChart_loc_meas [Finite κ] (e : κ → Fin m → α → V) (j : κ) :
    Measurable (auxChart_loc (Υ := Υ) e j) := by
  refine auxChart_meas_split (σ := fun q => q.1.1) (by fun_prop) fun s =>
    ⟨fun q => (q.2 ∘ e j (s j), q.1.2 j (s j)), ?_, ?_⟩
  · refine Measurable.prodMk (Measurable.of_eval fun p => ?_) (by fun_prop)
    exact (measurable_pi_apply (e j (s j) p)).comp measurable_snd
  · rintro q rfl
    rfl

omit [Fintype α] [Fintype V] in
private theorem auxChart_all_meas [Finite κ] (e : κ → Fin m → α → V) {D : Set ((α → ℝ) × Υ)}
    (hD : MeasurableSet D) : MeasurableSet (auxChart_all e D) := by
  rw [auxChart_all, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => auxChart_loc_meas e j hD

omit [Fintype α] [Fintype V] in
/-- The maps are measurable in the shifts, the labels and the field. -/
private theorem auxChart_map_meas [Finite κ] {T : Type*} [MeasurableSpace T]
    {e : κ → Fin m → α → V}
    (he : ∀ s : κ → Fin m, Function.Injective fun p : κ × α => e p.1 (s p.1) p.2)
    {θ : T → κ → (α → ℝ) × Υ → α → ℝ}
    (hθ : ∀ j, Measurable fun w : T × ((α → ℝ) × Υ) => θ w.1 j w.2) :
    Measurable fun w : T × (((κ → Fin m) × (κ → Fin m → Υ)) × (V → ℝ)) =>
      auxChart_map e (θ w.1) w.2 := by
  refine auxChart_meas_split (σ := fun q => q.2.1.1) (by fun_prop) fun s =>
    ⟨fun w => Function.extend (fun p : κ × α => e p.1 (s p.1) p.2)
      (fun p => θ w.1 p.1 (auxChart_loc e p.1 w.2) p.2) w.2.2, ?_, ?_⟩
  · refine auxChart_extend_meas (he s) (Measurable.of_eval fun p => ?_) (by fun_prop)
    exact (measurable_pi_apply p.2).comp
      ((hθ p.1).comp (measurable_fst.prodMk ((auxChart_loc_meas e p.1).comp measurable_snd)))
  · rintro w rfl
    rfl

variable [Fintype κ] {μ : Measure Υ} [IsProbabilityMeasure μ]

private theorem auxChart_sketch_prob : IsProbabilityMeasure (auxChart_sketch κ m μ) := by
  unfold auxChart_sketch
  infer_instance

attribute [local instance] auxChart_sketch_prob

omit [Fintype α] in
/-- An integral over labels and field is the mean over the choices. -/
private theorem auxChart_mean [NeZero m] [Fintype (κ → Fin m)]
    {g : ((κ → Fin m) × (κ → Fin m → Υ)) × (V → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g q ∂(auxChart_prior κ m μ).prod (stdGauss V) =
      (Fintype.card (κ → Fin m) : ℝ≥0∞)⁻¹ *
        ∑ s, ∫⁻ p, g ((s, p.1), p.2) ∂(auxChart_sketch κ m μ).prod (stdGauss V) := by
  have := auxChart_unif_prob (κ := κ) (m := m)
  rw [auxChart_prior, lintegral_prod _ hg.aemeasurable,
    lintegral_prod _ hg.lintegral_prod_right'.aemeasurable, auxChart_unif_lintegral]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  have : Measurable fun p : (κ → Fin m → Υ) × (V → ℝ) => g ((s, p.1), p.2) :=
    hg.comp (by fun_prop)
  rw [lintegral_prod _ this.aemeasurable]

private theorem auxChart_slice_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {γ : Measure B} [SFinite γ] {S : Set (A × B)} (hS : MeasurableSet S)
    {g : A × B → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in S, g p ∂ν.prod γ = ∫⁻ a, ∫⁻ b in {b | (a, b) ∈ S}, g (a, b) ∂γ ∂ν := by
  rw [← lintegral_indicator hS, lintegral_prod _ (hg.indicator hS).aemeasurable]
  refine lintegral_congr fun a => ?_
  have hSa : MeasurableSet {b | (a, b) ∈ S} := measurable_prodMk_left hS
  rw [← lintegral_indicator hSa]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The two comparisons for the law of sketches and field at a fixed choice. -/
private theorem auxChart_fixed {e : κ → Fin m → α → V} {s : κ → Fin m}
    (he : Function.Injective fun p : κ × α => e p.1 (s p.1) p.2) {θ : κ → (α → ℝ) × Υ → α → ℝ}
    (hθ : ∀ j, Measurable (θ j)) {D Rt : Set ((α → ℝ) × Υ)} (hD : MeasurableSet D)
    (hRt : MeasurableSet Rt) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ j Y, auxChart_Two c {X | (X, Y) ∈ D} {X | (X, Y) ∈ Rt} fun X => θ j (X, Y))
    {f : (κ → Fin m → Υ) × (V → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in {p | ((s, p.1), p.2) ∈ auxChart_all e D}, f (p.1, auxChart_map e θ ((s, p.1), p.2))
        ∂(auxChart_sketch κ m μ).prod (stdGauss V) ≤
      c ^ Fintype.card κ * ∫⁻ p, f p ∂(auxChart_sketch κ m μ).prod (stdGauss V) ∧
    ∫⁻ p in {p | ((s, p.1), p.2) ∈ auxChart_all e Rt}, f p
        ∂(auxChart_sketch κ m μ).prod (stdGauss V) ≤
      c ^ Fintype.card κ *
        ∫⁻ p in {p | ((s, p.1), p.2) ∈ auxChart_all e D}, f (p.1, auxChart_map e θ ((s, p.1), p.2))
          ∂(auxChart_sketch κ m μ).prod (stdGauss V) := by
  have hin : Measurable fun p : (κ → Fin m → Υ) × (V → ℝ) => ((s, p.1), p.2) := by fun_prop
  have hck : c ^ Fintype.card κ ≠ ∞ := ENNReal.pow_ne_top hc
  have hmap : Measurable fun p : (κ → Fin m → Υ) × (V → ℝ) =>
      auxChart_map e θ ((s, p.1), p.2) := by
    refine auxChart_extend_meas he (Measurable.of_eval fun p => ?_) (by fun_prop)
    exact (measurable_pi_apply p.2).comp ((hθ p.1).comp ((auxChart_loc_meas e p.1).comp hin))
  have hsl : ∀ Y : Υ, Measurable fun X : α → ℝ => (X, Y) := fun Y => by fun_prop
  have key : ∀ Y : κ → Fin m → Υ, auxChart_Two (c ^ Fintype.card κ)
      {X | ((s, Y), X) ∈ auxChart_all e D} {X | ((s, Y), X) ∈ auxChart_all e Rt}
      fun X => auxChart_map e θ ((s, Y), X) := fun Y =>
    auxChart_two_joint (e := fun j => e j (s j)) he
      (θ := fun j X => θ j (X, Y j (s j))) (fun j => (hθ j).comp (hsl _))
      (D := fun j => {X | (X, Y j (s j)) ∈ D}) (Rt := fun j => {X | (X, Y j (s j)) ∈ Rt})
      (fun j => hsl _ hD) (fun j => hsl _ hRt) hc fun j => h j _
  have hfY : ∀ Y, Measurable fun X => f (Y, X) := fun Y => hf.comp measurable_prodMk_left
  have mD : MeasurableSet {p : (κ → Fin m → Υ) × (V → ℝ) | ((s, p.1), p.2) ∈ auxChart_all e D} :=
    hin (auxChart_all_meas e hD)
  have mR : MeasurableSet {p : (κ → Fin m → Υ) × (V → ℝ) | ((s, p.1), p.2) ∈ auxChart_all e Rt} :=
    hin (auxChart_all_meas e hRt)
  have hF : Measurable fun p : (κ → Fin m → Υ) × (V → ℝ) =>
      f (p.1, auxChart_map e θ ((s, p.1), p.2)) := hf.comp (measurable_fst.prodMk hmap)
  rw [auxChart_slice_prod mD hF, auxChart_slice_prod mR hf, lintegral_prod _ hf.aemeasurable,
    ← lintegral_const_mul' _ _ hck, ← lintegral_const_mul' _ _ hck]
  exact ⟨lintegral_mono fun Y => (key Y _ (hfY Y)).1, lintegral_mono fun Y => (key Y _ (hfY Y)).2⟩

/-- The output law is at most a constant times the Gaussian law, §51.2 [sub:screen-2]. -/
private theorem auxChart_upper [NeZero m] {e : κ → Fin m → α → V}
    (he : ∀ s : κ → Fin m, Function.Injective fun p : κ × α => e p.1 (s p.1) p.2)
    {θ : κ → (α → ℝ) × Υ → α → ℝ} (hθ : ∀ j, Measurable (θ j)) {D Rt : Set ((α → ℝ) × Υ)}
    (hD : MeasurableSet D) (hRt : MeasurableSet Rt) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ j Y, auxChart_Two c {X | (X, Y) ∈ D} {X | (X, Y) ∈ Rt} fun X => θ j (X, Y)) :
    (((auxChart_prior κ m μ).prod (stdGauss V)).restrict (auxChart_all e D)).map
      (auxChart_map e θ) ≤ c ^ Fintype.card κ • stdGauss V := by
  classical
  have hmap : Measurable (auxChart_map e θ) :=
    (auxChart_map_meas (T := Unit) he (θ := fun _ => θ) fun j => (hθ j).comp measurable_snd).comp
      (measurable_prodMk_left (x := ()))
  refine Measure.le_iff.2 fun B hB => ?_
  have h1 : Measurable (B.indicator (1 : (V → ℝ) → ℝ≥0∞)) := measurable_one.indicator hB
  have h1' : Measurable fun q : ((κ → Fin m) × (κ → Fin m → Υ)) × (V → ℝ) =>
      B.indicator (1 : (V → ℝ) → ℝ≥0∞) (auxChart_map e θ q) := h1.comp hmap
  rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hB, lintegral_map h1 hmap,
    ← lintegral_indicator_one hB, ← lintegral_indicator (auxChart_all_meas e hD),
    auxChart_mean (h1'.indicator (auxChart_all_meas e hD))]
  set I := ∫⁻ x, B.indicator (1 : (V → ℝ) → ℝ≥0∞) x ∂stdGauss V with hI
  have h2 : ∀ s : κ → Fin m, ∫⁻ p, (auxChart_all e D).indicator
      (fun q => B.indicator (1 : (V → ℝ) → ℝ≥0∞) (auxChart_map e θ q)) ((s, p.1), p.2)
        ∂(auxChart_sketch κ m μ).prod (stdGauss V) ≤ c ^ Fintype.card κ * I := by
    intro s
    have h3 := (auxChart_fixed (μ := μ) (he s) hθ hD hRt hc h (h1.comp measurable_snd)).1
    have hin : Measurable fun p : (κ → Fin m → Υ) × (V → ℝ) => ((s, p.1), p.2) := by fun_prop
    have mD : MeasurableSet {p : (κ → Fin m → Υ) × (V → ℝ) |
        ((s, p.1), p.2) ∈ auxChart_all e D} := hin (auxChart_all_meas e hD)
    rw [← lintegral_indicator mD] at h3
    have h4 : ∫⁻ p, (B.indicator (1 : (V → ℝ) → ℝ≥0∞) ∘ Prod.snd) p
        ∂(auxChart_sketch κ m μ).prod (stdGauss V) = I :=
      (measurePreserving_snd (μ := auxChart_sketch κ m μ) (ν := stdGauss V)).lintegral_comp h1
    rw [h4] at h3
    exact h3
  calc _ ≤ (Fintype.card (κ → Fin m) : ℝ≥0∞)⁻¹ *
        ∑ _s : κ → Fin m, c ^ Fintype.card κ * I := by gcongr with s; exact h2 s
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]

/-- The Gaussian law under the output law: when outside `Ex` three quarters of the choices are
good, §51.2 [sub:screen-2]. -/
private theorem auxChart_lower [NeZero m] [DecidableEq κ] {e : κ → Fin m → α → V}
    (he : ∀ s : κ → Fin m, Function.Injective fun p : κ × α => e p.1 (s p.1) p.2)
    {θ : κ → (α → ℝ) × Υ → α → ℝ} (hθ : ∀ j, Measurable (θ j)) {D Rt : Set ((α → ℝ) × Υ)}
    (hD : MeasurableSet D) (hRt : MeasurableSet Rt) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ j Y, auxChart_Two c {X | (X, Y) ∈ D} {X | (X, Y) ∈ Rt} fun X => θ j (X, Y))
    (hcK : c ^ Fintype.card κ ≤ ENNReal.ofReal (3 / 2))
    {Ex : Set ((κ → Fin m → Υ) × (V → ℝ))} (hE : MeasurableSet Ex)
    (hgood : ∀ p ∉ Ex, ∃ S : Finset (κ → Fin m), (∀ s ∈ S, ((s, p.1), p.2) ∈ auxChart_all e Rt) ∧
      (3 / 4 : ℝ) * Fintype.card (κ → Fin m) ≤ S.card)
    {f : (V → ℝ) → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞} (hB : ∀ x, f x ≤ B) :
    ∫⁻ x, f x ∂stdGauss V ≤ 2 * ∫⁻ q in auxChart_all e D, f (auxChart_map e θ q)
        ∂(auxChart_prior κ m μ).prod (stdGauss V) +
      B * (auxChart_sketch κ m μ).prod (stdGauss V) Ex := by
  have hmap : Measurable (auxChart_map e θ) :=
    (auxChart_map_meas (T := Unit) he (θ := fun _ => θ) fun j => (hθ j).comp measurable_snd).comp
      (measurable_prodMk_left (x := ()))
  have hin : ∀ s : κ → Fin m,
      Measurable fun p : (κ → Fin m → Υ) × (V → ℝ) => ((s, p.1), p.2) := fun s => by fun_prop
  have hms : ∀ s : κ → Fin m, Measurable fun p : (κ → Fin m → Υ) × (V → ℝ) =>
      (p.1, auxChart_map e θ ((s, p.1), p.2)) := fun s =>
    measurable_fst.prodMk (hmap.comp (hin s))
  set β := (auxChart_sketch κ m μ).prod (stdGauss V) with hβ
  have hν : ∀ s : κ → Fin m, β.restrict {p | ((s, p.1), p.2) ∈ auxChart_all e Rt} ≤
      ENNReal.ofReal (3 / 2) • (β.restrict {p | ((s, p.1), p.2) ∈ auxChart_all e D}).map
        fun p => (p.1, auxChart_map e θ ((s, p.1), p.2)) := by
    intro s
    refine Measure.le_iff.2 fun A hA => ?_
    have h1 : Measurable (A.indicator (1 : (κ → Fin m → Υ) × (V → ℝ) → ℝ≥0∞)) :=
      measurable_one.indicator hA
    rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
      lintegral_map h1 (hms s)]
    exact (auxChart_fixed (μ := μ) (he s) hθ hD hRt hc h h1).2.trans (mul_le_mul_left hcK _)
  have h2 := mixture_lower (G := fun s : κ → Fin m => {p | ((s, p.1), p.2) ∈ auxChart_all e Rt})
    (fun s => hin s (auxChart_all_meas e hRt)) (by norm_num) le_rfl hν hE hgood
    (hf.comp measurable_snd) (fun p => hB p.2)
  have h3 : ∫⁻ p, (f ∘ Prod.snd) p ∂β = ∫⁻ x, f x ∂stdGauss V :=
    (measurePreserving_snd (μ := auxChart_sketch κ m μ) (ν := stdGauss V)).lintegral_comp hf
  rw [h3] at h2
  have h4 : ∫⁻ q in auxChart_all e D, f (auxChart_map e θ q)
      ∂(auxChart_prior κ m μ).prod (stdGauss V) = (Fintype.card (κ → Fin m) : ℝ≥0∞)⁻¹ *
        ∑ s : κ → Fin m, ∫⁻ p, (f ∘ Prod.snd) p
          ∂(β.restrict {p | ((s, p.1), p.2) ∈ auxChart_all e D}).map
            fun p => (p.1, auxChart_map e θ ((s, p.1), p.2)) := by
    have hfm : Measurable fun q : ((κ → Fin m) × (κ → Fin m → Υ)) × (V → ℝ) =>
        f (auxChart_map e θ q) := hf.comp hmap
    rw [← lintegral_indicator (auxChart_all_meas e hD),
      auxChart_mean (hfm.indicator (auxChart_all_meas e hD))]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    have mD : MeasurableSet {p : (κ → Fin m → Υ) × (V → ℝ) |
        ((s, p.1), p.2) ∈ auxChart_all e D} := hin s (auxChart_all_meas e hD)
    rw [lintegral_map (hf.comp measurable_snd) (hms s), ← lintegral_indicator mD]
    rfl
  rw [h4]
  exact h2

/-- The candidates of one cell with their sketches are independent. -/
private theorem auxChart_indep {e : κ → Fin m → α → V} (j : κ)
    (he : Function.Injective fun p : Fin m × α => e j p.1 p.2) :
    MeasurePreserving (fun (p : (κ → Fin m → Υ) × (V → ℝ)) i => (p.2 ∘ e j i, p.1 j i))
      ((auxChart_sketch κ m μ).prod (stdGauss V))
      (Measure.pi fun _ : Fin m => (stdGauss α).prod μ) := by
  have h1 : MeasurePreserving (fun Y : κ → Fin m → Υ => Y j) (auxChart_sketch κ m μ)
      (Measure.pi fun _ : Fin m => μ) :=
    measurePreserving_eval (fun _ : κ => Measure.pi fun _ : Fin m => μ) j
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin m) α ℝ).symm
      (Measure.pi fun _ : Fin m => stdGauss α) (stdGauss (Fin m × α)) := by
    refine ⟨(MeasurableEquiv.curry (Fin m) α ℝ).symm.measurable, ?_⟩
    refine (Measure.pi_eq fun B hB => ?_).symm
    rw [Measure.map_apply (MeasurableEquiv.curry (Fin m) α ℝ).symm.measurable
      (MeasurableSet.univ_pi hB)]
    have hset : (MeasurableEquiv.curry (Fin m) α ℝ).symm ⁻¹' Set.univ.pi B =
        Set.univ.pi fun i => Set.univ.pi fun a => B (i, a) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall]
      rfl
    rw [hset, Measure.pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [stdGauss, Measure.pi_pi]
  have h3 : MeasurePreserving (fun (X : V → ℝ) i => X ∘ e j i) (stdGauss V)
      (Measure.pi fun _ : Fin m => stdGauss α) :=
    (MeasurePreserving.symm _ h2).comp (auxChart_marginal he)
  have h4 := MeasurePreserving.symm _
    (measurePreserving_arrowProdEquivProdArrow (α → ℝ) Υ (Fin m) (fun _ => stdGauss α) fun _ => μ)
  exact h4.comp ((h3.prod h1).comp Measure.measurePreserving_swap)

omit [Fintype α] [Fintype V] [Fintype κ] in
/-- The exceptional set: in some cell `r` of the candidates fail. -/
private theorem auxChart_count_meas [Finite κ] (e : κ → Fin m → α → V) {Rt : Set ((α → ℝ) × Υ)}
    (hRt : MeasurableSet Rt) (r : ℕ) :
    MeasurableSet {p : (κ → Fin m → Υ) × (V → ℝ) | ∃ j, ∃ S : Finset (Fin m), S.card = r ∧
      ∀ i ∈ S, (p.2 ∘ e j i, p.1 j i) ∉ Rt} := by
  have h : ∀ j i, MeasurableSet {p : (κ → Fin m → Υ) × (V → ℝ) | (p.2 ∘ e j i, p.1 j i) ∉ Rt} := by
    intro j i
    have h1 : Measurable fun p : (κ → Fin m → Υ) × (V → ℝ) => (p.2 ∘ e j i, p.1 j i) := by
      refine Measurable.prodMk (Measurable.of_eval fun a => ?_) (by fun_prop)
      exact (measurable_pi_apply (e j i a)).comp measurable_snd
    exact h1 hRt.compl
  have e1 : {p : (κ → Fin m → Υ) × (V → ℝ) | ∃ j, ∃ S : Finset (Fin m), S.card = r ∧
      ∀ i ∈ S, (p.2 ∘ e j i, p.1 j i) ∉ Rt} = ⋃ j, ⋃ S : Finset (Fin m), ⋃ _ : S.card = r,
        ⋂ i ∈ S, {p | (p.2 ∘ e j i, p.1 j i) ∉ Rt} := by
    ext p
    simp
  rw [e1]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ =>
    Finset.measurableSet_biInter _ fun i _ => h j i

/-- The probability that in some cell `r` of the candidates fail. -/
private theorem auxChart_count {e : κ → Fin m → α → V}
    (he : ∀ j, Function.Injective fun p : Fin m × α => e j p.1 p.2) {Rt : Set ((α → ℝ) × Υ)}
    (hRt : MeasurableSet Rt) {p₀ : ℝ} (hp : 0 ≤ p₀)
    (h : ((stdGauss α).prod μ) Rtᶜ ≤ ENNReal.ofReal p₀) {r : ℕ} (hr : 1 ≤ r) :
    ((auxChart_sketch κ m μ).prod (stdGauss V)) {p | ∃ j, ∃ S : Finset (Fin m), S.card = r ∧
        ∀ i ∈ S, (p.2 ∘ e j i, p.1 j i) ∉ Rt} ≤
      ENNReal.ofReal (Fintype.card κ * (Real.exp 1 * m * p₀ / r) ^ r) := by
  set P := Measure.pi fun _ : Fin m => (stdGauss α).prod μ with hP
  have hA : ∀ i, MeasurableSet {z : Fin m → (α → ℝ) × Υ | z i ∈ Rtᶜ} := fun i =>
    measurable_pi_apply i hRt.compl
  have hind : ProbabilityTheory.iIndepSet (fun i => {z : Fin m → (α → ℝ) × Υ | z i ∈ Rtᶜ}) P := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hA]
    intro S
    exact (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m => (stdGauss α).prod μ)
      (X := fun _ z => z) fun _ => aemeasurable_id).measure_inter_preimage_eq_mul S
      (sets := fun _ => Rtᶜ) fun _ _ => hRt.compl
  have hone : ∀ i, P {z | z i ∈ Rtᶜ} ≤ ENNReal.ofReal p₀ := fun i =>
    ((measurePreserving_eval (fun _ : Fin m => (stdGauss α).prod μ) i).measure_preimage
      hRt.compl.nullMeasurableSet).trans_le h
  have hbin := binomial_fail hA hind hp hone hr
  have hm : MeasurableSet {z : Fin m → (α → ℝ) × Υ | ∃ S : Finset (Fin m), S.card = r ∧
      ∀ i ∈ S, z ∈ {z : Fin m → (α → ℝ) × Υ | z i ∈ Rtᶜ}} := by
    have e1 : {z : Fin m → (α → ℝ) × Υ | ∃ S : Finset (Fin m), S.card = r ∧
        ∀ i ∈ S, z ∈ {z : Fin m → (α → ℝ) × Υ | z i ∈ Rtᶜ}} =
        ⋃ S : Finset (Fin m), ⋃ _ : S.card = r, ⋂ i ∈ S, {z | z i ∈ Rtᶜ} := by
      ext z
      simp
    rw [e1]
    exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ =>
      Finset.measurableSet_biInter _ fun i _ => hA i
  have hset : {p : (κ → Fin m → Υ) × (V → ℝ) | ∃ j, ∃ S : Finset (Fin m), S.card = r ∧
      ∀ i ∈ S, (p.2 ∘ e j i, p.1 j i) ∉ Rt} =
      ⋃ j, (fun (p : (κ → Fin m → Υ) × (V → ℝ)) i => (p.2 ∘ e j i, p.1 j i)) ⁻¹'
        {z | ∃ S : Finset (Fin m), S.card = r ∧
          ∀ i ∈ S, z ∈ {z : Fin m → (α → ℝ) × Υ | z i ∈ Rtᶜ}} := by
    ext p
    simp
  rw [hset, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((Real.exp 1 * m * p₀ / r) ^ r))
    fun j _ => ?_).trans_eq ?_
  · rw [(auxChart_indep (μ := μ) j (he j)).measure_preimage hm.nullMeasurableSet]
    exact hbin
  · rw [Finset.card_univ, nsmul_eq_mul]

/-- The probability that a test fails at the chosen square of some cell. -/
private theorem auxChart_test [NeZero m] {e : κ → Fin m → α → V}
    (he : ∀ j i, Function.Injective (e j i)) {S : Set ((α → ℝ) × Υ)} (hS : MeasurableSet S) :
    ((auxChart_prior κ m μ).prod (stdGauss V)) (auxChart_all e S)ᶜ ≤
      Fintype.card κ * ((stdGauss α).prod μ) Sᶜ := by
  classical
  have h1 : ∀ j, ((auxChart_prior κ m μ).prod (stdGauss V)) (auxChart_loc e j ⁻¹' Sᶜ) =
      ((stdGauss α).prod μ) Sᶜ := by
    intro j
    have hm := auxChart_loc_meas (Υ := Υ) e j hS.compl
    rw [← lintegral_indicator_one hm, auxChart_mean (measurable_one.indicator hm)]
    have h2 : ∀ s : κ → Fin m, ∫⁻ p, (auxChart_loc e j ⁻¹' Sᶜ).indicator
        (1 : ((κ → Fin m) × (κ → Fin m → Υ)) × (V → ℝ) → ℝ≥0∞) ((s, p.1), p.2)
          ∂(auxChart_sketch κ m μ).prod (stdGauss V) = ((stdGauss α).prod μ) Sᶜ := by
      intro s
      have h3 : MeasurePreserving (fun p : (κ → Fin m → Υ) × (V → ℝ) =>
          (p.2 ∘ e j (s j), p.1 j (s j))) ((auxChart_sketch κ m μ).prod (stdGauss V))
          ((stdGauss α).prod μ) := by
        have h4 : MeasurePreserving (fun Y : κ → Fin m → Υ => Y j (s j))
            (auxChart_sketch κ m μ) μ :=
          (measurePreserving_eval (fun _ : Fin m => μ) (s j)).comp
            (measurePreserving_eval (fun _ : κ => Measure.pi fun _ : Fin m => μ) j)
        exact ((auxChart_marginal (he j (s j))).prod h4).comp Measure.measurePreserving_swap
      rw [← h3.measure_preimage hS.compl.nullMeasurableSet,
        ← lintegral_indicator_one (h3.measurable hS.compl)]
      rfl
    rw [Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
  have h2 : (auxChart_all e S)ᶜ = ⋃ j, auxChart_loc (Υ := Υ) e j ⁻¹' Sᶜ := by
    ext q
    simp [auxChart_all]
  rw [h2]
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Laws

/-! ### The numbers, §51.2 [sub:screen-2] -/

/-- The rows with an exponential: the summed Schur error and the failure of the Schur test. -/
private theorem auxChart_num_exp {a' D : ℝ} (ha : 0 < a') (hD : 0 < D) (Cp : ℝ) :
    ∃ U : ℝ, 4 ≤ U ∧ ∀ u v k : ℝ, U ≤ u → u ≤ v → 0 ≤ k → k ≤ u ^ (42 : ℝ) →
      k * Real.exp (-((a' + D + 1) * v)) ≤ Real.exp (-(a' * u)) ∧
      k * (Cp * Real.exp (-(accA (a' + D + 1) * v))) ≤ Real.exp (-(D * u)) := by
  have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 42
  have hK : 0 < (max 1 Cp)⁻¹ := inv_pos.2 (lt_max_of_lt_left one_pos)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hK))
  refine ⟨max U 4, le_max_right _ _, fun u v k hu huv hk hk42 => ?_⟩
  have hu4 : 4 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have h1 := hU u ((le_max_left _ _).trans hu)
  have hK0 : 0 < max 1 Cp := lt_max_of_lt_left one_pos
  have h2 : max 1 Cp * u ^ 42 ≤ Real.exp u := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos u), inv_mul_eq_div,
      lt_div_iff₀ hK0] at h1
    linarith
  rw [show (42 : ℝ) = ((42 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hk42
  have h3 : max 1 Cp * k ≤ Real.exp u := (mul_le_mul_of_nonneg_left hk42 hK0.le).trans h2
  have h4 : k ≤ Real.exp u :=
    (le_mul_of_one_le_left hk (le_max_left 1 Cp)).trans h3
  have h5 : k * Cp ≤ Real.exp u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 Cp) hk).trans h3
  have hv0 : 0 < v := by linarith
  constructor
  · calc _ ≤ Real.exp u * Real.exp (-((a' + D + 1) * v)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
      _ ≤ _ := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have e1 := mul_le_mul_of_nonneg_left huv (by linarith : 0 ≤ a' + D + 1)
          have e2 := mul_pos hD hu0
          linarith
  · calc _ = k * Cp * Real.exp (-(accA (a' + D + 1) * v)) := by ring
      _ ≤ Real.exp u * Real.exp (-(accA (a' + D + 1) * v)) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _)
      _ ≤ _ := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have e1 := mul_le_mul_of_nonneg_left huv
            (by unfold accA; linarith : 0 ≤ accA (a' + D + 1))
          have e2 : accA (a' + D + 1) * u = 100 * (a' * u) + 100 * (D * u) + 10100 * u := by
            unfold accA; ring
          have e3 := mul_pos hD hu0
          have e4 := mul_pos ha hu0
          linarith

/-- The rows with powers: the shifts are in the domain of the charts, and the log Jacobians of all
cells add up to at most `1/4`. -/
private theorem auxChart_num_pow {u v C W k : ℝ} (hu : 4 ≤ u) (huv : u ≤ v) (hvu : v ≤ u ^ 2)
    (hC : 1 ≤ C) (hW : 4 * C + 43 ≤ W) (hk : k ≤ u ^ (42 : ℝ)) :
    u ^ (-W) ≤ v ^ (-(2 * C)) ∧ k * (v ^ C * u ^ (-W)) ≤ 1 / 4 := by
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have v0 : 0 < v := by linarith
  have hsq : ∀ s : ℝ, (u ^ 2) ^ s = u ^ (2 * s) := fun s => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul u0.le]
    norm_num
  constructor
  · calc u ^ (-W) ≤ u ^ (2 * -(2 * C)) := Real.rpow_le_rpow_of_exponent_le u1 (by linarith)
      _ = (u ^ 2) ^ (-(2 * C)) := (hsq _).symm
      _ ≤ v ^ (-(2 * C)) := Real.rpow_le_rpow_of_nonpos v0 hvu (by linarith)
  · have h1 : v ^ C ≤ u ^ (2 * C) := by
      rw [← hsq]
      exact Real.rpow_le_rpow v0.le hvu (by linarith)
    calc k * (v ^ C * u ^ (-W)) ≤ u ^ (42 : ℝ) * (u ^ (2 * C) * u ^ (-W)) := by gcongr
      _ = u ^ (42 + (2 * C + -W)) := by rw [Real.rpow_add u0, Real.rpow_add u0]
      _ ≤ u ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le u1 (by linarith)
      _ = u⁻¹ := Real.rpow_neg_one u
      _ ≤ 1 / 4 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) hu

/-- The factor of the two comparisons for all cells. -/
private theorem auxChart_num_jac {l : ℕ} {k : ℝ} (h : l * k ≤ 1 / 4) :
    ENNReal.ofReal (Real.exp k) ^ l ≤ ENNReal.ofReal (3 / 2) := by
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
  refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 h).trans ?_)
  exact (Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)).trans
    (by norm_num)

/-- The parameters of the charts of side `n = 32 N₀`. -/
private theorem auxChart_par {B Cr u₁ u v M d : ℝ} {N₀ : ℕ} (hB : 4 ≤ B) (hu : 1 ≤ u)
    (hu₁ : u₁ ≤ v) (huv : u ≤ v) (hM : 1 ≤ M) (hlog : Real.log M ≤ 13 * v) (hd : |d| * M ≤ 2 * v)
    (hN : N₀ = ⌊Real.sqrt M * v ^ (-(24 * B))⌋₊) (hfine : v ^ (1200000 * B) ≤ N₀) :
    ChartPar B Cr u₁ v M d N₀ (32 * N₀) (min ⌈Cr * v ^ 3⌉₊ (4 * (32 * N₀))) ∧ 1 ≤ N₀ ∧
      ((32 * N₀ : ℕ) : ℝ) ≤ 40 * Real.sqrt M * u ^ (-(24 * B)) ∧ u ^ (24 * B) ≤ Real.sqrt M := by
  have hv : 1 ≤ v := hu.trans huv
  have v0 : 0 < v := by linarith
  have u0 : 0 < u := by linarith
  have hN1 : 1 ≤ v ^ (1200000 * B) := Real.one_le_rpow hv (by linarith)
  have hN0 : (N₀ : ℝ) ≤ Real.sqrt M * v ^ (-(24 * B)) := by
    rw [hN]
    exact Nat.floor_le (by positivity)
  have hle : v ^ (-(24 * B)) ≤ u ^ (-(24 * B)) :=
    Real.rpow_le_rpow_of_nonpos u0 huv (by linarith)
  refine ⟨⟨hu₁, hM, hlog, hd, hN, hfine, le_rfl, by omega, rfl⟩, ?_, ?_, ?_⟩
  · exact_mod_cast hN1.trans hfine
  · have h1 := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg M)
    have h2 : 0 ≤ Real.sqrt M * u ^ (-(24 * B)) := by positivity
    push_cast
    linarith
  · have h1 : 1 ≤ Real.sqrt M * v ^ (-(24 * B)) := hN1.trans (hfine.trans hN0)
    rw [Real.rpow_neg v0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at h1
    exact (Real.rpow_le_rpow u0.le huv (by linarith)).trans h1

/-- Two disjoint squares of side `n ≥ 32` need a torus of side at least `n + 2`. -/
private theorem auxChart_room {m : ℕ} (hn : 32 ≤ n) (hm : 2 ≤ m) {a : Fin m → Site N}
    (hcard : ∀ i, (latBox (a i) n n).card = n ^ 2)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ latBox (a i) n n, ∀ y ∈ latBox (a j) n n, 2 ≤ torusDist x y) :
    n + 2 ≤ N := by
  classical
  have hdis : Disjoint (latBox (a ⟨0, by omega⟩) n n) (latBox (a ⟨1, by omega⟩) n n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have := hsep _ _ (by simp) x hx x hy
    rw [auxChart_dist_self] at this
    omega
  have h1 := Finset.card_le_univ (latBox (a ⟨0, by omega⟩) n n ∪ latBox (a ⟨1, by omega⟩) n n)
  rw [Finset.card_union_of_disjoint hdis, hcard, hcard, Fintype.card_prod, ZMod.card] at h1
  by_contra hlt
  have h2 : N * N ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Under the law of the cube all variables are in `[-1, 1]`. -/
private theorem auxChart_cube (κ : Type) [Fintype κ] : ∀ᵐ t ∂cubeLaw κ, ∀ j, |t j| ≤ 1 := by
  have : IsProbabilityMeasure jitter := ⟨by
    rw [jitter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have h : ∀ᵐ x ∂jitter, |x| ≤ 1 := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact abs_le.2 hx
  exact ae_all_iff.2 fun j =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : κ => jitter)).eventually h

/-- An event that holds for all variables in the cube outside a set of the first law. -/
private theorem auxChart_prod_le {X κ : Type} [Fintype κ] [MeasurableSpace X] {β : Measure X}
    {t : ℝ≥0∞} {B : Set X} (hB : β B ≤ t) {A : Set (X × (κ → ℝ))}
    (hA : ∀ r ∈ A, r.1 ∈ B ∨ ¬ ∀ j, |r.2 j| ≤ 1) : (β.prod (cubeLaw κ)) A ≤ t := by
  have h1 : cubeLaw κ {s | ¬ ∀ j, |s j| ≤ 1} = 0 := ae_iff.1 (auxChart_cube κ)
  have hsub : A ⊆ B ×ˢ Set.univ ∪ Set.univ ×ˢ {s | ¬ ∀ j, |s j| ≤ 1} := fun w hw =>
    (hA w hw).imp (fun h => ⟨h, trivial⟩) fun h => ⟨trivial, h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, h1, mul_zero, add_zero, measure_univ, mul_one]
  exact hB

/-! ### The auxiliary pins, §51.2 [sub:screen-2] -/

section Build

attribute [local instance] auxChart_std auxChart_sketch_prob auxChart_unif_prob

/-- The map of a chart at the shift `t` of `H`, which is the perturbation `-t` of the pencil. -/
def auxChart_theta {Υ : Type} (Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ)
    (τ : ℝ → (Sq n → ℝ) × Υ → ℝ) (t : ℝ) (w : (Sq n → ℝ) × Υ) : Sq n → ℝ := Φ (τ (-t) w) w

/-- The auxiliary pins: a choice of one of the `m` squares in each cell, a sketch for every square,
the field restricted to the inner domains of the chosen charts, and the maps of these charts. -/
def auxChart_sys {κ Υ : Type} [Fintype κ] [MeasurableSpace Υ] {m : ℕ} (μ : Measure Υ)
    (a : κ → Fin m → Site N) (o : Sq n) (Dom : Set ((Sq n → ℝ) × Υ))
    (Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ) (τ : ℝ → (Sq n → ℝ) × Υ → ℝ) : PinSys N κ where
  Lb := (κ → Fin m) × (κ → Fin m → Υ)
  lab := auxChart_prior κ m μ
  dens := (auxChart_all (fun j i => auxChart_site (a j i)) Dom).indicator 1
  pos := fun l j => auxChart_site (a j (l.1 j)) o
  reg := fun l => ⋃ j, Set.range (auxChart_site (n := n) (a j (l.1 j)))
  map := fun t => auxChart_map (fun j i => auxChart_site (a j i)) fun j => auxChart_theta Φ τ (t j)

variable {κ Υ : Type} [Fintype κ] [MeasurableSpace Υ] {m : ℕ} {μ : Measure Υ}
  [IsProbabilityMeasure μ] {a : κ → Fin m → Site N} {o : Sq n}
  {Dom Ret Sk : Set ((Sq n → ℝ) × Υ)} {b : (Sq n → ℝ) × Υ → Sq n → ℝ}
  {Φ : ℝ → (Sq n → ℝ) × Υ → Sq n → ℝ} {τ J : ℝ → (Sq n → ℝ) × Υ → ℝ}
  {DomC : Υ → Set (Sq n → ℂ)} {v C C₁ D₀ : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem auxChart_theta_meas (h : ChartMap v C C₁ D₀ o μ Dom Ret b Φ τ J) :
    Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => auxChart_theta Φ τ p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × ((Sq n → ℝ) × Υ) => τ (-p.1) p.2 :=
    h.meas_time.comp (measurable_fst.neg.prodMk measurable_snd)
  exact h.meas_flow.comp (h1.prodMk measurable_snd)

omit [IsProbabilityMeasure μ] in
/-- The two comparisons for one chart at a small shift. -/
private theorem auxChart_two_chart (h : ChartMap v C C₁ D₀ o μ Dom Ret b Φ τ J) (hv : 0 ≤ v)
    {t w : ℝ} (ht : |t| ≤ w) (hw : w ≤ v ^ (-(2 * C))) (Y : Υ) :
    auxChart_Two (ENNReal.ofReal (Real.exp (v ^ C * w))) {X | (X, Y) ∈ Dom} {X | (X, Y) ∈ Ret}
      fun X => auxChart_theta Φ τ t (X, Y) := by
  have hX : Measurable fun X : Sq n → ℝ => (X, Y) := by fun_prop
  have ht' : |-t| ≤ v ^ (-(2 * C)) := by
    rw [abs_neg]
    exact ht.trans hw
  refine auxChart_two_of_density (J := fun X => J (-t) (X, Y))
    ((auxChart_theta_meas h).comp (measurable_prodMk_left.comp hX)) (hX h.meas_dom)
    (fun X hXD => ?_) (h.move_density _ ht' Y).2 fun X hXR => h.move_cover _ hXR _ ht'
  refine ((h.move_small _ hXD _ ht').2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rwa [abs_neg]

/-- The properties of the auxiliary pins from those of the charts and the rows of the numbers. -/
private theorem auxChart_isAux [NeZero m] {M E w ε δ u Cp a₀ : ℝ} {mid : κ → Finset (Site N)}
    (h : ChartMap v C C₁ D₀ o μ Dom Ret b Φ τ J)
    (hF : ChartFine v C a₀ Cp M (4 - E) o μ Dom Sk Φ τ DomC) (hv : 0 ≤ v)
    (hn : κ → n + 2 ≤ N) (hsub : ∀ j i, latBox (a j i) n n ⊆ mid j)
    (hsep : ∀ j i i', i ≠ i' → ∀ x ∈ latBox (a j i) n n, ∀ y ∈ latBox (a j i') n n,
      2 ≤ torusDist x y)
    (hmid : ∀ i j, i ≠ j → ∀ x ∈ mid i, ∀ y ∈ mid j, 2 ≤ torusDist x y) (hw0 : 0 ≤ w)
    (hw : w ≤ v ^ (-(2 * C))) (hjac : Fintype.card κ * (v ^ C * w) ≤ 1 / 4)
    (hε : Fintype.card κ * Real.exp (-(a₀ * v)) ≤ ε)
    (hδ : Fintype.card κ * (Cp * Real.exp (-(accA a₀ * v))) ≤ δ)
    (hu : 2 ≤ u) (hdis : v ^ (-D₀) ≤ u ^ (-200 : ℝ))
    (hsel : Fintype.card κ * (Real.exp 1 * m * u ^ (-200 : ℝ) / (⌊u ^ (-60 : ℝ) * m⌋₊ + 1 : ℕ)) ^
        (⌊u ^ (-60 : ℝ) * m⌋₊ + 1) ≤ δ)
    (hfrac : 3 / 4 ≤ (1 - u ^ (-60 : ℝ)) ^ Fintype.card κ) :
    IsAux M E w ε δ mid (auxChart_sys μ a o Dom Φ τ) := by
  classical
  have hbox : ∀ j i p, auxChart_site (n := n) (a j i) p ∈ latBox (a j i) n n := fun j i p =>
    (auxChart_mem_box _ _).2 ⟨p, rfl⟩
  set e : κ → Fin m → Sq n → Site N := fun j i => auxChart_site (a j i) with he
  have he1 : ∀ j i, Function.Injective (e j i) := fun j i =>
    auxChart_site_inj (by have := hn j; omega) _
  have hne : ∀ x : Site N, ¬ 2 ≤ torusDist x x := fun x => by
    rw [auxChart_dist_self]
    omega
  have he2 : ∀ s : κ → Fin m, Function.Injective fun p : κ × Sq n => e p.1 (s p.1) p.2 := by
    rintro s ⟨i, p⟩ ⟨j, q⟩ hpq
    dsimp only at hpq
    have hij : i = j := by
      by_contra hij
      refine hne _ (hmid i j hij _ (hsub i (s i) (hbox _ _ p)) _ ?_)
      change e i (s i) p ∈ mid j
      rw [hpq]
      exact hsub j (s j) (hbox _ _ q)
    subst hij
    rw [he1 _ _ hpq]
  have he3 : ∀ j, Function.Injective fun p : Fin m × Sq n => e j p.1 p.2 := by
    rintro j ⟨i, p⟩ ⟨i', q⟩ hpq
    dsimp only at hpq
    have hij : i = i' := by
      by_contra hij
      refine hne _ (hsep j i i' hij _ (hbox _ _ p) _ ?_)
      change e j i p ∈ latBox (a j i') n n
      rw [hpq]
      exact hbox _ _ q
    subst hij
    rw [he1 _ _ hpq]
  have hθ : ∀ (t : κ → ℝ) (j : κ), Measurable (auxChart_theta Φ τ (t j)) := fun t j =>
    (auxChart_theta_meas h).comp measurable_prodMk_left
  have hθj : ∀ j, Measurable fun x : (κ → ℝ) × ((Sq n → ℝ) × Υ) =>
      auxChart_theta Φ τ (x.1 j) x.2 := fun j => by
    have hp : Measurable fun x : (κ → ℝ) × ((Sq n → ℝ) × Υ) => (x.1 j, x.2) := by fun_prop
    exact (auxChart_theta_meas h).comp hp
  have hmapm : Measurable fun q : (κ → ℝ) × (((κ → Fin m) × (κ → Fin m → Υ)) × (Site N → ℝ)) =>
      auxChart_map e (fun j => auxChart_theta Φ τ (q.1 j)) q.2 :=
    auxChart_map_meas he2 (θ := fun (t : κ → ℝ) j => auxChart_theta Φ τ (t j)) hθj
  have hmap_at : ∀ (t : κ → ℝ) (q : ((κ → Fin m) × (κ → Fin m → Υ)) × (Site N → ℝ)) (j : κ)
      (p : Sq n), auxChart_map e (fun j => auxChart_theta Φ τ (t j)) q (e j (q.1.1 j) p) =
        auxChart_theta Φ τ (t j) (auxChart_loc e j q) p := fun t q j p =>
    (he2 q.1.1).extend_apply
      (fun p : κ × Sq n => auxChart_theta Φ τ (t p.1) (auxChart_loc e p.1 q) p.2) q.2 (j, p)
  have hmap_off : ∀ (t : κ → ℝ) (q : ((κ → Fin m) × (κ → Fin m → Υ)) × (Site N → ℝ)) (x : Site N),
      (∀ j p, e j (q.1.1 j) p ≠ x) →
        auxChart_map e (fun j => auxChart_theta Φ τ (t j)) q x = q.2 x := fun t q x hx =>
    Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx p.1 p.2 hp
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (v ^ C * w)) with hc
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hcK : c ^ Fintype.card κ ≤ ENNReal.ofReal (3 / 2) := auxChart_num_jac hjac
  have htwo : ∀ t : κ → ℝ, (∀ j, |t j| ≤ w) → ∀ j Y, auxChart_Two c {X | (X, Y) ∈ Dom}
      {X | (X, Y) ∈ Ret} fun X => auxChart_theta Φ τ (t j) (X, Y) := fun t ht j Y =>
    auxChart_two_chart h hv (ht j) hw Y
  have hbase : (auxChart_sys μ a o Dom Φ τ).base =
      ((auxChart_prior κ m μ).prod (stdGauss (Site N))).restrict (auxChart_all e Dom) :=
    withDensity_indicator_one (auxChart_all_meas e h.meas_dom)
  have hprob : IsProbabilityMeasure (auxChart_prior κ m μ) := by
    unfold auxChart_prior
    infer_instance
  -- the exceptional set
  set r : ℕ := ⌊u ^ (-60 : ℝ) * m⌋₊ + 1 with hr
  set Ex : Set ((κ → Fin m → Υ) × (Site N → ℝ)) := {p | ∃ j, ∃ S : Finset (Fin m), S.card = r ∧
    ∀ i ∈ S, (p.2 ∘ e j i, p.1 j i) ∉ Ret} with hEx
  have hEm : MeasurableSet Ex := auxChart_count_meas e h.meas_ret r
  have u0 : 0 < u := by linarith
  have hEp : ((auxChart_sketch κ m μ).prod (stdGauss (Site N))) Ex ≤ ENNReal.ofReal δ :=
    (auxChart_count he3 h.meas_ret (Real.rpow_nonneg u0.le _)
      (h.discard.trans (ENNReal.ofReal_le_ofReal hdis)) (Nat.succ_le_succ (Nat.zero_le _))).trans
      (ENNReal.ofReal_le_ofReal hsel)
  have hθ0 : 0 ≤ u ^ (-60 : ℝ) := Real.rpow_nonneg u0.le _
  have hθ1 : u ^ (-60 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hgood : ∀ p ∉ Ex, ∃ S : Finset (κ → Fin m),
      (∀ s ∈ S, ((s, p.1), p.2) ∈ auxChart_all e Ret) ∧
        (3 / 4 : ℝ) * Fintype.card (κ → Fin m) ≤ S.card := by
    intro p hp
    set bad : κ → Finset (Fin m) := fun j =>
      Finset.univ.filter fun i => (p.2 ∘ e j i, p.1 j i) ∉ Ret with hbad
    have hb : ∀ j, ((bad j).card : ℝ) ≤ u ^ (-60 : ℝ) * m := by
      intro j
      have h1 : (bad j).card < r := by
        by_contra hge
        obtain ⟨S, hS, hSr⟩ := Finset.exists_subset_card_eq (not_lt.1 hge)
        exact hp ⟨j, S, hSr, fun i hi => (Finset.mem_filter.1 (hS hi)).2⟩
      have h2 : (bad j).card ≤ ⌊u ^ (-60 : ℝ) * m⌋₊ := by omega
      exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
    refine ⟨Finset.univ.filter fun s : κ → Fin m => ∀ j, s j ∉ bad j, fun s hs j => ?_, ?_⟩
    · have h1 := (Finset.mem_filter.1 hs).2 j
      by_contra h2
      exact h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
    · refine le_trans ?_ (good_fraction hθ0 hθ1 bad hb)
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right hfrac (by positivity)
  refine
    { prob := hprob
      meas_dens := measurable_one.indicator (auxChart_all_meas e h.meas_dom)
      dens_le := fun q => Set.indicator_le (fun _ _ => le_rfl) _
      meas_pos := fun j x => ?_
      meas_map := hmapm
      pos_mem := fun l j => hsub j (l.1 j) (hbox _ _ o)
      reg_sub := fun l x hx => ?_
      off := fun t q x hx => ?_
      upper := fun t ht => ?_
      lower := fun f hf B hfB => ?_
      schur := ?_ }
  · have h1 : Measurable fun l : (κ → Fin m) × (κ → Fin m → Υ) => l.1 j := by fun_prop
    exact h1 (t := {i | auxChart_site (a j i) o = x}) .of_discrete
  · obtain ⟨j, p, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨j, hsub j (l.1 j) (hbox _ _ p)⟩
  · have h1 : ∀ j p, e j (q.1.1 j) p ≠ x := fun j p hp => hx (Set.mem_iUnion.2 ⟨j, p, hp⟩)
    have h2 : (∑ j, if e j (q.1.1 j) o = x then t j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right (h1 j o)
    refine Eq.trans ?_ (congrArg (fun s => q.2 x + Real.sqrt M * s) h2).symm
    rw [mul_zero, add_zero]
    exact hmap_off t q x h1
  · rw [hbase]
    refine (auxChart_upper he2 (hθ t) h.meas_dom h.meas_ret hct (htwo t ht)).trans ?_
    refine Measure.le_iff.2 fun A _ => ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_left (hcK.trans ?_) _
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have main : ∀ᵐ t ∂cubeLaw κ, ∫⁻ x, f x ∂stdGauss (Site N) ≤
        2 * (∫⁻ q, f ((auxChart_sys μ a o Dom Φ τ).map (fun j => w * t j) q)
          ∂(auxChart_sys μ a o Dom Φ τ).base) + B * ENNReal.ofReal δ := by
      filter_upwards [auxChart_cube κ] with t ht
      have hwt : ∀ j, |w * t j| ≤ w := fun j => by
        rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_of_le_one_right hw0 (ht j)
      rw [hbase]
      refine (auxChart_lower (μ := μ) he2 (hθ fun j => w * t j) h.meas_dom h.meas_ret hct
        (htwo _ hwt) hcK hEm hgood hf hfB).trans ?_
      exact add_le_add le_rfl (mul_le_mul_right hEp _)
    calc ∫⁻ x, f x ∂stdGauss (Site N)
        = ∫⁻ _, (∫⁻ x, f x ∂stdGauss (Site N)) ∂cubeLaw κ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono_ae main
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const, measure_univ, mul_one]
  · set β := ((auxChart_prior κ m μ).prod (stdGauss (Site N))).restrict (auxChart_all e Dom) with hβ
    have hT : β (auxChart_all e (Dom ∩ Sk))ᶜ ≤ ENNReal.ofReal δ := by
      have h1 : (auxChart_all e (Dom ∩ Sk))ᶜ ⊆ (auxChart_all e Dom)ᶜ ∪ (auxChart_all e Sk)ᶜ := by
        intro q hq
        by_contra hc
        rw [Set.mem_union, not_or, Set.notMem_compl_iff, Set.notMem_compl_iff] at hc
        exact hq fun j => ⟨hc.1 j, hc.2 j⟩
      have h2 : β (auxChart_all e Dom)ᶜ = 0 := by
        rw [hβ, Measure.restrict_apply (auxChart_all_meas e h.meas_dom).compl,
          Set.compl_inter_self, measure_empty]
      have h3 : β (auxChart_all e Sk)ᶜ ≤ ENNReal.ofReal δ := by
        refine (Measure.restrict_apply_le _ _).trans ((auxChart_test he1 hF.meas_test).trans ?_)
        refine (mul_le_mul_right hF.test_prob _).trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hδ
      refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
      rwa [h2, zero_add]
    rw [hbase]
    refine auxChart_prod_le hT fun q hq => ?_
    by_contra hc
    obtain ⟨hq1, hq2⟩ := not_or.1 hc
    replace hq1 := Set.notMem_compl_iff.1 hq1
    replace hq2 := not_not.1 hq2
    refine hq ?_
    have hy : ∀ j, |-(w * q.2 j)| ≤ v ^ (-(2 * C)) := fun j => by
      rw [abs_neg, abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_right hw0 (hq2 j)).trans hw
    obtain ⟨g1, g2, g3⟩ := auxChart_exterior (a := fun j => a j (q.1.1.1 j)) hn
      (fun i j hij p p' => hmid i j hij _ (hsub i _ (hbox _ _ p)) _ (hsub j _ (hbox _ _ p'))) o
      (M := M) (E := E) (Real.exp_nonneg (-(a₀ * v))) (X := q.1.2)
      (Z := (auxChart_sys μ a o Dom Φ τ).map (fun j => w * q.2 j) q.1) (t := fun j => w * q.2 j)
      (Y := fun j => auxChart_theta Φ τ (w * q.2 j) (auxChart_loc e j q.1))
      (fun j p => hmap_at (fun j => w * q.2 j) q.1 j p)
      fun j => hF.exterior _ (hq1 j) _ (hy j)
    exact ⟨g1, g2, auxChart_opLe_mono g3 hε⟩

end Build

/-- Auxiliary pins by charts, §51.2 [sub:screen-2]: for cells whose middle parts contain a rectangle
of scale `u^{-20}` and are not next to each other, with charts of precision `v` between `u` and
`u²`, in the fine regime of §44.2 for `v` at the power `B`. §51 has `v = u` and §61 has `v = u²`.
The order of the constants: accuracy `a'` and exceptional order `D`, then `B`, then `W`. -/
theorem exists_aux_chart : ∀ a' D : ℝ, 0 < a' → 0 < D → ∃ B₁ : ℝ, 4 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
    ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∃ u₀ : ℝ, ∀ (u v M E : ℝ), u₀ ≤ u → u ≤ v →
    v ≤ u ^ 2 → u ≤ M → Real.log M ≤ 13 * v → |4 - E| * M ≤ 2 * v →
    v ^ (1200000 * B) ≤ ⌊Real.sqrt M * v ^ (-(24 * B))⌋₊ →
    ∀ (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] (mid : κ → Finset (Site N)),
    (∀ j, ∃ Q ⊆ mid j, IsBox (Real.sqrt (u / M)) (u ^ (-20 : ℝ)) 16 Q) →
    (∀ i j, i ≠ j → ∀ x ∈ mid i, ∀ y ∈ mid j, 2 ≤ torusDist x y) →
    (Fintype.card κ : ℝ) ≤ u ^ (42 : ℝ) →
    ∃ S : PinSys N κ,
      IsAux M E (u ^ (-W)) (Real.exp (-(a' * u))) (Real.exp (-(D * u))) mid S := by
  intro a' D ha hD
  obtain ⟨B₀, HC⟩ := pr_chart (a' + D + 1) (by linarith)
  refine ⟨max B₀ 4, le_max_right _ _, fun B hB => ?_⟩
  have hB4 : 4 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨C, C₁, Cr, Cp, u₁, -, HC⟩ := HC B 201 ((le_max_left _ _).trans hB) (by norm_num)
  refine ⟨4 * C + 43, fun W hW => ?_⟩
  obtain ⟨u₂, -, hsel⟩ := selection_row D
  obtain ⟨u₃, hsq⟩ := candidate_squares B hB4
  obtain ⟨u₄, hu₄, hexp⟩ := auxChart_num_exp ha hD Cp
  refine ⟨max (max u₁ u₂) (max u₃ u₄), fun u v M E hu huv hvu huM hlog hE hfine N _ κ _ mid hQ
    hmid hcard => ?_⟩
  simp only [max_le_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
  have h4 : 4 ≤ u := hu₄.trans hu4
  have u0 : 0 < u := by linarith
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, N₀ = ⌊Real.sqrt M * v ^ (-(24 * B))⌋₊ := ⟨_, rfl⟩
  rw [← hN₀] at hfine
  obtain ⟨hPar, hN1, hn40, hsM⟩ := auxChart_par (Cr := Cr) hB4 (by linarith) (hu1.trans huv) huv
    (by linarith) hlog hE hN₀ hfine
  set n : ℕ := 32 * N₀ with hn
  have hcen : IsCenter (n := n) (⟨16 * N₀, by omega⟩, ⟨16 * N₀, by omega⟩) := by
    have : |(2 * (16 * N₀ : ℕ) : ℤ) - n| ≤ 2 := by
      rw [abs_le]
      omega
    exact ⟨this, this⟩
  obtain ⟨Dom, Ret, Sk, b, Φ, τ, J, DomC, -, -, -, hmap, -, hfn⟩ := HC _ _ _ _ _ _ hPar _ hcen
  have hC1 : 1 ≤ C := by linarith [hmap.exponents.1, hmap.exponents.2]
  choose Q hQ1 hQ2 using hQ
  have hsq' := fun j => hsq u M hu3 huM N n (Q j) (by omega) hn40 hsM (hQ2 j)
  choose a ha1 ha2 using hsq'
  obtain ⟨p1, p2⟩ := auxChart_num_pow h4 huv hvu hC1 hW hcard
  obtain ⟨e1, e2⟩ := hexp u v _ hu4 huv (Nat.cast_nonneg _) hcard
  obtain ⟨s1, s2⟩ := hsel u hu2 _ hcard
  have hm2 : 2 ≤ ⌈u ^ (120 : ℝ)⌉₊ := by
    have h1 : u ^ (1 : ℝ) ≤ u ^ (120 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    have h2 : (2 : ℝ) ≤ ⌈u ^ (120 : ℝ)⌉₊ := by linarith [Nat.le_ceil (u ^ (120 : ℝ))]
    exact_mod_cast h2
  have : NeZero ⌈u ^ (120 : ℝ)⌉₊ := ⟨by omega⟩
  have := auxChart_std (Bd n × Fin (min ⌈Cr * v ^ 3⌉₊ (4 * n)))
  have hdis : v ^ (-201 : ℝ) ≤ u ^ (-200 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos u0 huv (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  exact ⟨_, auxChart_isAux (a := a) hmap hfn (by linarith)
    (fun j => auxChart_room (by omega) hm2 (fun i => (ha1 j i).2) (ha2 j))
    (fun j i => (ha1 j i).1.trans (hQ1 j)) ha2 hmid (Real.rpow_nonneg u0.le _) p1 p2 e1 e2
    (by linarith) hdis s1 s2⟩

end AndersonEdge.Screen
