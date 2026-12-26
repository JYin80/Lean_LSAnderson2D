module

public import AndersonEdge.Jump.State
public import AndersonEdge.Native.Scale

/-!
# The column of the resolvent identity

§35.2 [sub:compress-3], the first half of the proof of (35.8) [eq:I9]: `G = F − h²Ff_y` with the
unit-height resolvent `F` of the native potential, and the local second norm of `f_y = h^{−2}WGe_y`.
-/

@[expose] public section

open Matrix Finset
open Anderson2D Anderson2D.Flow Anderson2D.Grid AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The second norm in the measure `μ = h²#` on every square of scaled side at most one is at most
`t`, §35.2 [sub:compress-3]. -/
def LocalL2 (h t : ℝ) (f : Site l → ℂ) : Prop :=
  ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
    h ^ 2 * ∑ y ∈ latBox x m m, ‖f y‖ ^ 2 ≤ t ^ 2

/-- The matrix `h^{−2}WG` whose columns are the `f_y` of §35.2 [sub:compress-3],
`W = G^{−1} − F^{−1} = ih² − βdiag(ν) − ∑_jB_j + diag(Z₂)`. -/
def jumpCol (h : ℝ) (Z₂ : Site l → ℝ) {nl : ℕ} (B : Fin nl → Matrix (Site l) (Site l) ℂ)
    (d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  (((h ^ 2)⁻¹ : ℝ) : ℂ) • (pertW h d.β d.ν ((diagonal fun x => (Z₂ x : ℂ)) - ∑ j, B j) * d.G)

/-! ### The resolvent identity -/

/-- The kernel of a state is the inverse of the pencil at its variance and field. -/
private lemma column_green {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {p : (Site l → ℝ) × ℝ}
    {d : RespData l} (h : d = stateData' H0 E γ p) :
    d.G = (fieldPencil (respHam' H0 p.1) E d.β d.ν)⁻¹ := by
  subst h
  simp only [stateData', stateG']

/-- The difference of the pencil of the state and the unit-height pencil of the native potential is
`W = ih² − βdiag(ν) − ∑_jB_j + diag(Z₂)`, §35.2 [sub:compress-3]. -/
private lemma column_diff (B₀ : Matrix (Site l) (Site l) ℂ) (h E β : ℝ) (ν : Site l → ℂ)
    (Z₁ Z₂ : Site l → ℝ) :
    fieldPencil (respHam' (Anderson2D.hopping l - B₀) fun a => Z₁ a + Z₂ a) E β ν -
        fieldPencil (respHam Z₁) E 1 (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) =
      pertW h β ν ((diagonal fun x => (Z₂ x : ℂ)) - B₀) := by
  ext a c
  by_cases hac : a = c
  · subst hac
    simp only [fieldPencil, respHam, respHam', pertW, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, one_apply_eq, diagonal_apply_eq, smul_eq_mul, Complex.ofReal_one,
      Complex.ofReal_add]
    ring
  · simp only [fieldPencil, respHam, respHam', pertW, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, one_apply_ne hac, diagonal_apply_ne _ hac, smul_eq_mul, mul_zero]
    ring

/-- The resolvent identity of §35.2 [sub:compress-3]: `G_{xy} = F_{xy} − h²∑_zF_{xz}f_y(z)`. -/
theorem column_resolvent {κ : ℝ} {m : ℕ} {u h E r b : ℝ} {Z₁ Z₂ : Site l → ℝ} {nl : ℕ}
    {cg : Fin nl → Spatial.CellGrid l} {B : Fin nl → Matrix (Site l) (Site l) ℂ} {d : RespData l}
    (H : JumpIn κ m u h E r b Z₁ Z₂ cg B d) (hκ : 0 ≤ κ) (x y : Site l) :
    d.G x y = unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z₁ x y -
      (h ^ 2 : ℝ) * ∑ z, unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z₁ x z *
        jumpCol h Z₂ B d z y := by
  have hh : 0 < h := H.scale.mesh.1
  have hh2 : h ^ 2 ≠ 0 := (pow_pos hh 2).ne'
  have hK : 1 ≤ u ^ κ := Real.one_le_rpow (by linarith [H.range.1]) hκ
  obtain ⟨P, hP⟩ : ∃ P, P = fieldPencil (respHam' (Anderson2D.hopping l - ∑ j, B j)
    fun a => Z₁ a + Z₂ a) E d.β d.ν := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fieldPencil (respHam Z₁) E 1
    (fun _ : Site l => ((h ^ 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hG : d.G = P⁻¹ := by
    have h0 := column_green H.state
    dsimp only at h0
    rw [hP]
    exact h0
  have hPdet : IsUnit P.det := by
    have h1 : IsUnit d.G.det := (jumpIn_basic H).2.2.2.2.2.2.2.1
    rw [hG] at h1
    exact isUnit_nonsing_inv_det_iff.1 h1
  have hQdet : IsUnit Q.det := by
    obtain ⟨C, -, HD⟩ := restart_decay
    rw [hQ]
    refine (HD l u h E (u ^ κ) 1 1 Z₁ _ H.scale hK le_rfl one_pos le_rfl H.native.full
      (fun _ => ?_) fun _ => ?_).1
    · rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero, abs_zero, one_mul]
      exact sq_nonneg h
    · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, one_mul]
  have hW : pertW h d.β d.ν ((diagonal fun x => (Z₂ x : ℂ)) - ∑ j, B j) = P - Q := by
    rw [hP, hQ]
    exact (column_diff _ h E d.β d.ν Z₁ Z₂).symm
  have h1 : Q⁻¹ * ((P - Q) * P⁻¹) = Q⁻¹ - P⁻¹ := by
    rw [Matrix.sub_mul, mul_nonsing_inv P hPdet, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, nonsing_inv_mul Q hQdet, Matrix.one_mul]
  have h2 : Q⁻¹ * jumpCol h Z₂ B d = (((h ^ 2)⁻¹ : ℝ) : ℂ) • (Q⁻¹ - P⁻¹) := by
    unfold jumpCol
    rw [hW, hG, Matrix.mul_smul, h1]
  have h3 := congrFun (congrFun h2 x) y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h3
  have hF : unitG E (fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I) Z₁ = Q⁻¹ := by
    rw [hQ]; simp only [unitG]
  rw [hF, hG, h3, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hh2, Complex.ofReal_one,
    one_mul, sub_sub_cancel]

/-! ### The signed blocks on a square -/

/-- A point within cyclic distance `n` of `a` lies on the arc of `2n + 1` points centred at `a`. -/
private lemma column_arc {n : ℕ} {a b : ZMod l} (h : cyclicDist a b ≤ n) :
    ∃ i, i < 2 * n + 1 ∧ a - (n : ZMod l) + (i : ZMod l) = b := by
  rcases min_le_iff.1 h with h1 | h1
  · refine ⟨n - (a - b).val, by omega, ?_⟩
    rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]
    ring
  · refine ⟨n + (b - a).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring

/-- A ball of the max distance with radius `n` has at most `(2n + 1)²` sites. -/
private lemma column_ball (y : Site l) (n : ℕ) (S : Finset (Site l))
    (hS : ∀ z ∈ S, torusDist y z ≤ n) : S.card ≤ (2 * n + 1) * (2 * n + 1) := by
  have h1 : S ⊆ latBox (y.1 - (n : ZMod l), y.2 - (n : ZMod l)) (2 * n + 1) (2 * n + 1) := by
    intro z hz
    have h2 := hS z hz
    obtain ⟨i, hi, e1⟩ := column_arc (le_trans (le_max_left _ _) h2)
    obtain ⟨j, hj, e2⟩ := column_arc (le_trans (le_max_right _ _) h2)
    refine Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2
      ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩, Prod.ext e1 e2⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans_eq ?_)
  rw [Finset.card_product, Finset.card_range]

/-- One layer of signed blocks on a square of scaled side at most one, applied to a field bounded by
`t`: the block sees only the cells that meet the square, §35.2 [sub:compress-3]. -/
private lemma column_layer {h K t : ℝ} {nl : ℕ} {cg : Fin nl → Spatial.CellGrid l}
    {B : Fin nl → Matrix (Site l) (Site l) ℂ} (hS : SignedLayers h K cg B) (hh : 0 < h)
    (hh1 : h ≤ 1) {f : Site l → ℂ} (hf : ∀ x, ‖f x‖ ≤ t) (j : Fin nl) (x : Site l) (m : ℕ)
    (hm1 : 1 ≤ m) (hml : m ≤ l) (hm : h * m ≤ 1) :
    ∑ y ∈ latBox x m m, ‖(B j *ᵥ f) y‖ ^ 2 ≤ 9 * K ^ 5 * h ^ 2 * t ^ 2 := by
  have hK := hS.one_le
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨I, hI⟩ : ∃ I, I = (latBox x m m).image (cg j).cell := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Site l), S = univ.filter fun z => (cg j).cell z ∈ I :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ, g = fun z => if z ∈ S then f z else 0 := ⟨_, rfl⟩
  have h1 : ∀ y ∈ latBox x m m, (B j *ᵥ f) y = (B j *ᵥ g) y := by
    intro y hy
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ S
    · simp only [hg, ite_eq_left hz]
    · have h2 : (cg j).cell y ≠ (cg j).cell z := fun e => hz (by
        rw [hSdef, Finset.mem_filter, hI, ← e]
        exact ⟨mem_univ _, Finset.mem_image_of_mem _ hy⟩)
      simp only [hS.block j y z h2, zero_mul]
  have h2 : ∑ z, ‖g z‖ ^ 2 ≤ (S.card : ℝ) * t ^ 2 := by
    have e : ∑ z, ‖g z‖ ^ 2 = ∑ z ∈ S, ‖f z‖ ^ 2 := by
      have e1 : ∀ z, ‖g z‖ ^ 2 = if z ∈ S then ‖f z‖ ^ 2 else 0 := fun z => by
        simp only [hg]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun z _ => e1 z, Finset.sum_ite_mem, univ_inter]
    rw [e, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hf z) 2
  have h3 : (S.card : ℝ) ≤ K * (9 * K ^ 2 / h ^ 2) := by
    obtain ⟨n, hn⟩ : ∃ n, n = ⌊K / h⌋₊ := ⟨_, rfl⟩
    have hKh : 1 ≤ K / h := (one_le_div hh).2 (hh1.trans hK)
    have hnK : (n : ℝ) ≤ K / h := hn ▸ Nat.floor_le (div_nonneg hK0 hh.le)
    have hcell : ∀ c ∈ I, ((univ.filter fun z => (cg j).cell z = c).card : ℝ) ≤
        9 * K ^ 2 / h ^ 2 := by
      intro c hc
      rw [hI] at hc
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
      have h4 := column_ball y n (univ.filter fun z => (cg j).cell z = (cg j).cell y)
        fun z hz => by
          rw [hn]
          refine Nat.le_floor ((le_div_iff₀' hh).2 ?_)
          exact hS.range j y z (Finset.mem_filter.1 hz).2.symm
      have h5 : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * (K / h) := by push_cast; linarith
      calc _ ≤ (((2 * n + 1) * (2 * n + 1) : ℕ) : ℝ) := by exact_mod_cast h4
        _ = ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by rw [Nat.cast_mul, sq]
        _ ≤ (3 * (K / h)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2
        _ = 9 * K ^ 2 / h ^ 2 := by ring
    have h6 : S ⊆ I.biUnion fun c => univ.filter fun z => (cg j).cell z = c := by
      intro z hz
      rw [hSdef, Finset.mem_filter] at hz
      exact Finset.mem_biUnion.2 ⟨_, hz.2, Finset.mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    have h7 := (Finset.card_le_card h6).trans Finset.card_biUnion_le
    have h8 : (I.card : ℝ) ≤ K := hI ▸ hS.meet j x m hm1 hml hm
    calc (S.card : ℝ) ≤ ∑ c ∈ I, ((univ.filter fun z => (cg j).cell z = c).card : ℝ) := by
          exact_mod_cast h7
      _ ≤ (I.card : ℝ) * (9 * K ^ 2 / h ^ 2) := by
          rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hcell
      _ ≤ K * (9 * K ^ 2 / h ^ 2) := mul_le_mul_of_nonneg_right h8 (by positivity)
  calc ∑ y ∈ latBox x m m, ‖(B j *ᵥ f) y‖ ^ 2
      = ∑ y ∈ latBox x m m, ‖(B j *ᵥ g) y‖ ^ 2 :=
        Finset.sum_congr rfl fun y hy => by rw [h1 y hy]
    _ ≤ ∑ y, ‖(B j *ᵥ g) y‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ (K * h ^ 2) ^ 2 * ∑ z, ‖g z‖ ^ 2 := hS.norm j g
    _ ≤ (K * h ^ 2) ^ 2 * (K * (9 * K ^ 2 / h ^ 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)))
          (sq_nonneg _)
    _ = 9 * K ^ 5 * h ^ 2 * t ^ 2 := by
        have := hh.ne'
        field_simp

/-- The part of the signed blocks in `f_y`, §35.2 [sub:compress-3]: a block sees the column on the
cells that meet the square, whose range enters only as a power of `u`. -/
theorem column_blocks (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (u h t : ℝ)
    (nl : ℕ) (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ)
    (f : Site l → ℂ), 2 ≤ u → 0 < h → h ≤ 1 → 2 ≤ h * l → SignedLayers h (u ^ κ) cg B →
    (∀ x, ‖f x‖ ≤ t) →
      LocalL2 h (u ^ C₀ * t) fun x => (((h ^ 2)⁻¹ : ℝ) : ℂ) * ((∑ j, B j) *ᵥ f) x := by
  refine ⟨4 * κ + 2, by linarith, ?_⟩
  intro l _ u h t nl cg B f hu hh hh1 _ hS hf x m hm1 hml hm
  have hu0 : 0 < u := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K, K = u ^ κ := ⟨_, rfl⟩
  rw [← hKdef] at hS
  have hK := hS.one_le
  have hK0 : 0 ≤ K := by linarith
  have hpow : u ^ (4 * κ + 2) = K ^ 4 * u ^ 2 := by
    rw [Real.rpow_add hu0, mul_comm 4 κ, hKdef, ← Real.rpow_mul_natCast hu0.le,
      Real.rpow_two]
    norm_num
  have h1 : ∀ y, ‖(((h ^ 2)⁻¹ : ℝ) : ℂ) * ((∑ j, B j) *ᵥ f) y‖ ^ 2 ≤
      ((h ^ 2)⁻¹) ^ 2 * ((nl : ℝ) * ∑ j, ‖(B j *ᵥ f) y‖ ^ 2) := by
    intro y
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Matrix.sum_mulVec, Finset.sum_apply]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ j, ∑ y ∈ latBox x m m, ‖(B j *ᵥ f) y‖ ^ 2 ≤
      (nl : ℝ) * (9 * K ^ 5 * h ^ 2 * t ^ 2) := by
    refine (Finset.sum_le_sum fun j _ =>
      column_layer hS hh hh1 hf j x m hm1 hml hm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (nl : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS.layers 2
  have h4 : 9 * K ^ 7 ≤ K ^ 8 * u ^ 4 := by
    have h5 : (2 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu 4
    have h6 : K ^ 7 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
    calc 9 * K ^ 7 ≤ u ^ 4 * K ^ 8 :=
          mul_le_mul (le_trans (by norm_num) h5) h6 (pow_nonneg hK0 _) (pow_nonneg hu0.le _)
      _ = K ^ 8 * u ^ 4 := mul_comm _ _
  calc h ^ 2 * ∑ y ∈ latBox x m m, ‖(((h ^ 2)⁻¹ : ℝ) : ℂ) * ((∑ j, B j) *ᵥ f) y‖ ^ 2
      ≤ h ^ 2 * ∑ y ∈ latBox x m m,
          ((h ^ 2)⁻¹) ^ 2 * ((nl : ℝ) * ∑ j, ‖(B j *ᵥ f) y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h1 y) (sq_nonneg _)
    _ = (h ^ 2)⁻¹ * ((nl : ℝ) * ∑ j, ∑ y ∈ latBox x m m, ‖(B j *ᵥ f) y‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        have := hh.ne'
        field_simp
    _ ≤ (h ^ 2)⁻¹ * ((nl : ℝ) * ((nl : ℝ) * (9 * K ^ 5 * h ^ 2 * t ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
          (by positivity)
    _ = (nl : ℝ) ^ 2 * (9 * K ^ 5 * t ^ 2) := by
        have := hh.ne'
        field_simp
    _ ≤ K ^ 2 * (9 * K ^ 5 * t ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 9 * K ^ 7 * t ^ 2 := by ring
    _ ≤ K ^ 8 * u ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = (u ^ (4 * κ + 2) * t) ^ 2 := by rw [hpow]; ring

/-! ### The local second norm of the columns -/

/-- The entries of the kernel of a state are at most `e^b`, since the weight is at most one. -/
private lemma column_entry {κ : ℝ} {m : ℕ} {u h E r b : ℝ} {Z₁ Z₂ : Site l → ℝ} {nl : ℕ}
    {cg : Fin nl → Spatial.CellGrid l} {B : Fin nl → Matrix (Site l) (Site l) ℂ} {d : RespData l}
    (H : JumpIn κ m u h E r b Z₁ Z₂ cg B d) (x y : Site l) : ‖d.G x y‖ ≤ Real.exp b := by
  have h1 : jumpW (ellOf d) m x y ≤ 1 := by
    unfold jumpW
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    have : 0 ≤ (torusDist x y : ℝ) / ellOf d := by unfold ellOf; positivity
    linarith
  exact (H.weight x y).trans (mul_le_of_le_one_right (Real.exp_pos b).le h1)

/-- `column_blocks` at a column of the kernel: the signed part of `f_y`. -/
private lemma column_use_blocks (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (l : ℕ) [NeZero l] (m : ℕ) (u h E r b : ℝ) (Z₁ Z₂ : Site l → ℝ) (nl : ℕ)
      (cg : Fin nl → Spatial.CellGrid l) (B : Fin nl → Matrix (Site l) (Site l) ℂ)
      (d : RespData l), JumpIn κ m u h E r b Z₁ Z₂ cg B d → ∀ y,
      LocalL2 h (u ^ C₀ * Real.exp b)
        fun x => (((h ^ 2)⁻¹ : ℝ) : ℂ) * ((∑ j, B j) *ᵥ fun z => d.G z y) x := by
  obtain ⟨C₀, h0, H⟩ := column_blocks κ hκ
  refine ⟨C₀, h0, fun l _ m u h E r b Z₁ Z₂ nl cg B d HI y => ?_⟩
  exact H l u h (Real.exp b) nl cg B _ HI.range.1 HI.scale.mesh.1 HI.scale.mesh.2 HI.scale.side
    HI.blocks fun x => column_entry HI x y

/-- The three parts of `f_y`: the diagonal `ih² − βdiag(ν)`, the marked diagonal and the signed
blocks. -/
private lemma column_split (h : ℝ) (Z₂ : Site l → ℝ) {nl : ℕ}
    (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l) (x y : Site l) :
    jumpCol h Z₂ B d x y =
      (((h ^ 2)⁻¹ : ℝ) : ℂ) * ((((h ^ 2 : ℝ) : ℂ) * Complex.I - (d.β : ℂ) * d.ν x) * d.G x y) +
        (((h ^ 2)⁻¹ : ℝ) : ℂ) * ((Z₂ x : ℂ) * d.G x y) -
        (((h ^ 2)⁻¹ : ℝ) : ℂ) * ((∑ j, B j) *ᵥ fun z => d.G z y) x := by
  have h1 : ((∑ j, B j) * d.G) x y = ((∑ j, B j) *ᵥ fun z => d.G z y) x := by
    simp only [Matrix.mul_apply, mulVec, dotProduct]
  unfold jumpCol pertW
  rw [Matrix.smul_apply, Matrix.add_mul, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply,
    diagonal_mul, diagonal_mul, h1, smul_eq_mul]
  ring

/-- The local second norm of every column `f_y` is at most `e^{C₀b}`, §35.2 [sub:compress-3]. -/
theorem column_local (κ : ℝ) (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (l : ℕ) [NeZero l] (m : ℕ)
    (u h E r b : ℝ) (Z₁ Z₂ : Site l → ℝ) (nl : ℕ) (cg : Fin nl → Spatial.CellGrid l)
    (B : Fin nl → Matrix (Site l) (Site l) ℂ) (d : RespData l),
    JumpIn κ m u h E r b Z₁ Z₂ cg B d →
    ∀ y, LocalL2 h (Real.exp (C₀ * b)) fun x => jumpCol h Z₂ B d x y := by
  obtain ⟨C, hC, HB⟩ := column_use_blocks κ hκ
  refine ⟨C + κ + 5, by linarith, ?_⟩
  intro l _ m u h E r b Z₁ Z₂ nl cg B d H y x n hn1 hnl hn
  obtain ⟨hu, hr, hb, hlog⟩ := H.range
  have hu0 : 0 < u := by linarith
  have hh : 0 < h := H.scale.mesh.1
  have hh0 := hh.ne'
  obtain ⟨-, hβ, -, -, hν, -⟩ := jumpIn_basic H
  have hβ0 : 0 ≤ d.β := by rw [hβ]; positivity
  have hβh : d.β ≤ h ^ 2 / 2 := by
    have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hβ]
    calc h ^ 2 * Real.exp (-r) / u ≤ h ^ 2 * 1 / 2 := by gcongr
      _ = h ^ 2 / 2 := by rw [mul_one]
  have hG := fun z => column_entry H z y
  have hq : 2 ≤ Real.exp b := le_trans (by linarith) (Real.add_one_le_exp b)
  have hupow : ∀ p : ℝ, 0 ≤ p → u ^ p ≤ Real.exp (p * b) := fun p hp => by
    rw [Real.rpow_def_of_pos hu0, mul_comm p]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlog hp)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.exp ((2 * C + 2 * κ + 6) * b) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := hQ ▸ Real.exp_pos _
  have hexp : ∀ p : ℝ, p ≤ 2 * C + 2 * κ + 6 → Real.exp (p * b) ≤ Q := fun p hp =>
    hQ ▸ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hp (by linarith))
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Site l → ℂ, a₁ = fun z => (((h ^ 2)⁻¹ : ℝ) : ℂ) *
    ((((h ^ 2 : ℝ) : ℂ) * Complex.I - (d.β : ℂ) * d.ν z) * d.G z y) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : Site l → ℂ, a₂ = fun z => (((h ^ 2)⁻¹ : ℝ) : ℂ) *
    ((Z₂ z : ℂ) * d.G z y) := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a₃ : Site l → ℂ, a₃ = fun z => (((h ^ 2)⁻¹ : ℝ) : ℂ) *
    ((∑ j, B j) *ᵥ fun w => d.G w y) z := ⟨_, rfl⟩
  have hni : ‖(((h ^ 2)⁻¹ : ℝ) : ℂ)‖ = (h ^ 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- the diagonal `ih² − βdiag(ν)`
  have h1 : h ^ 2 * ∑ z ∈ latBox x n n, ‖a₁ z‖ ^ 2 ≤ Q := by
    have e1 : ∀ z, ‖a₁ z‖ ≤ Real.exp b * Real.exp b := by
      intro z
      have e2 : ‖((h ^ 2 : ℝ) : ℂ) * Complex.I - (d.β : ℂ) * d.ν z‖ ≤
          h ^ 2 * Real.exp b := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg h), Real.norm_of_nonneg hβ0]
        have e3 : ‖d.ν z‖ ≤ Real.exp b := hν z ▸ column_entry H z z
        have e4 := mul_le_mul hβh e3 (norm_nonneg _) (by positivity)
        have e5 := mul_le_mul_of_nonneg_left hq (sq_nonneg h)
        linarith
      simp only [ha₁]
      rw [norm_mul, norm_mul, hni]
      calc (h ^ 2)⁻¹ * (‖((h ^ 2 : ℝ) : ℂ) * Complex.I - (d.β : ℂ) * d.ν z‖ * ‖d.G z y‖)
          ≤ (h ^ 2)⁻¹ * (h ^ 2 * Real.exp b * Real.exp b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul e2 (hG z) (norm_nonneg _) (by positivity))
              (by positivity)
        _ = Real.exp b * Real.exp b := by field_simp
    have e6 : ((latBox x n n).card : ℝ) ≤ n * n := by
      have : (latBox x n n).card ≤ n * n :=
        Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_range])
      exact_mod_cast this
    have e7 : ∑ z ∈ latBox x n n, ‖a₁ z‖ ^ 2 ≤ (n * n : ℝ) * (Real.exp b * Real.exp b) ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun z _ =>
        pow_le_pow_left₀ (norm_nonneg _) (e1 z) 2).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right e6 (sq_nonneg _)
    have e8 : (h * n) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hn
    have e9 : (Real.exp b * Real.exp b) ^ 2 = Real.exp (4 * b) := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]
      exact congrArg Real.exp (by push_cast; ring)
    calc h ^ 2 * ∑ z ∈ latBox x n n, ‖a₁ z‖ ^ 2
        ≤ h ^ 2 * ((n * n : ℝ) * (Real.exp b * Real.exp b) ^ 2) :=
          mul_le_mul_of_nonneg_left e7 (sq_nonneg _)
      _ = (h * n) ^ 2 * Real.exp (4 * b) := by rw [e9]; ring
      _ ≤ Real.exp (4 * b) := mul_le_of_le_one_left (Real.exp_pos _).le e8
      _ ≤ Q := hexp 4 (by linarith)
  -- the marked diagonal
  have h2 : h ^ 2 * ∑ z ∈ latBox x n n, ‖a₂ z‖ ^ 2 ≤ Q := by
    have e1 : ∀ z, ‖a₂ z‖ ^ 2 ≤ ((h ^ 2)⁻¹ * Real.exp b) ^ 2 * Z₂ z ^ 2 := by
      intro z
      have e2 : ‖a₂ z‖ ≤ (h ^ 2)⁻¹ * Real.exp b * |Z₂ z| := by
        simp only [ha₂]
        rw [norm_mul, norm_mul, hni, Complex.norm_real, Real.norm_eq_abs, mul_assoc,
          mul_comm (Real.exp b)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG z) (abs_nonneg _))
          (by positivity)
      refine (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans_eq ?_
      rw [mul_pow _ |Z₂ z|, sq_abs]
    have e3 : ∑ z ∈ latBox x n n, ‖a₂ z‖ ^ 2 ≤
        ((h ^ 2)⁻¹ * Real.exp b) ^ 2 * (u ^ κ * h ^ 2) := by
      refine (Finset.sum_le_sum fun z _ => e1 z).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (H.marked x n hn1 hnl hn) (sq_nonneg _)
    have e4 : Real.exp b ^ 2 = Real.exp (2 * b) := by
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat]
    calc h ^ 2 * ∑ z ∈ latBox x n n, ‖a₂ z‖ ^ 2
        ≤ h ^ 2 * (((h ^ 2)⁻¹ * Real.exp b) ^ 2 * (u ^ κ * h ^ 2)) :=
          mul_le_mul_of_nonneg_left e3 (sq_nonneg _)
      _ = u ^ κ * Real.exp b ^ 2 := by field_simp
      _ ≤ Real.exp (κ * b) * Real.exp (2 * b) := by
          rw [e4]
          exact mul_le_mul_of_nonneg_right (hupow κ hκ) (Real.exp_pos _).le
      _ = Real.exp ((κ + 2) * b) := by rw [← Real.exp_add, add_mul]
      _ ≤ Q := hexp _ (by linarith)
  -- the signed blocks
  have h3 : h ^ 2 * ∑ z ∈ latBox x n n, ‖a₃ z‖ ^ 2 ≤ Q := by
    have e1 := HB l m u h E r b Z₁ Z₂ nl cg B d H y x n hn1 hnl hn
    simp only [ha₃]
    refine e1.trans ?_
    have e2 : u ^ C * Real.exp b ≤ Real.exp ((C + 1) * b) := by
      rw [add_mul, one_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hupow C (by linarith)) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
      e2 2).trans ?_
    rw [← Real.exp_natCast_mul, ← mul_assoc]
    exact hexp _ (by push_cast; linarith)
  have h4 : ∀ z, ‖jumpCol h Z₂ B d z y‖ ^ 2 ≤
      3 * (‖a₁ z‖ ^ 2 + ‖a₂ z‖ ^ 2 + ‖a₃ z‖ ^ 2) := by
    intro z
    have e1 : jumpCol h Z₂ B d z y = a₁ z + a₂ z - a₃ z := by
      rw [column_split]
      simp only [ha₁, ha₂, ha₃]
    have e2 : ‖jumpCol h Z₂ B d z y‖ ≤ ‖a₁ z‖ + ‖a₂ z‖ + ‖a₃ z‖ := by
      rw [e1]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans ?_
    nlinarith [sq_nonneg (‖a₁ z‖ - ‖a₂ z‖), sq_nonneg (‖a₂ z‖ - ‖a₃ z‖),
      sq_nonneg (‖a₁ z‖ - ‖a₃ z‖)]
  have h5 : 9 * Q ≤ Real.exp ((C + κ + 5) * b) ^ 2 := by
    have e1 : (9 : ℝ) ≤ Real.exp (4 * b) := by
      have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have e3 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) e2 4
      rw [← Real.exp_natCast_mul] at e3
      refine le_trans (le_trans (by norm_num) e3) (Real.exp_le_exp.2 ?_)
      push_cast
      linarith
    have e4 : Real.exp ((C + κ + 5) * b) ^ 2 = Real.exp (4 * b) * Q := by
      rw [hQ, ← Real.exp_natCast_mul, ← Real.exp_add]
      exact congrArg Real.exp (by push_cast; ring)
    rw [e4]
    exact mul_le_mul_of_nonneg_right e1 hQ0.le
  calc h ^ 2 * ∑ z ∈ latBox x n n, ‖jumpCol h Z₂ B d z y‖ ^ 2
      ≤ h ^ 2 * ∑ z ∈ latBox x n n, 3 * (‖a₁ z‖ ^ 2 + ‖a₂ z‖ ^ 2 + ‖a₃ z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => h4 z) (sq_nonneg _)
    _ = 3 * ((h ^ 2 * ∑ z ∈ latBox x n n, ‖a₁ z‖ ^ 2) +
          (h ^ 2 * ∑ z ∈ latBox x n n, ‖a₂ z‖ ^ 2) +
          (h ^ 2 * ∑ z ∈ latBox x n n, ‖a₃ z‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring
    _ ≤ 9 * Q := by linarith
    _ ≤ Real.exp ((C + κ + 5) * b) ^ 2 := h5

end AndersonEdge
