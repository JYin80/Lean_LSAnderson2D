module

public import AndersonEdge.Assembly.PathTiles

/-!
# The residuals of the path

§§32.3, 33.1 and 35: the signed blocks and the diagonal of the supertiles with the static mask, and
the change of the diagonal at `i`.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Assign Anderson2D.Spatial
open Anderson2D.Forest Anderson2D.Stage AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

variable {l l' n : ℕ} [NeZero l] [NeZero l'] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-! ### Signed factors -/

omit [NeZero l] [NeZero l'] in
/-- The scale `D = u^{1e-4}` to a power at most `10⁴` is at most `u`, §31.1. -/
private lemma pathResid_scale {u e : ℝ} (hu : 1 ≤ u) (he : e ≤ 10000) : scaleD u ^ e ≤ u := by
  have hu0 : 0 ≤ u := by linarith
  unfold scaleD
  rw [← Real.rpow_mul hu0]
  refine (Real.rpow_le_rpow_of_exponent_le hu ?_).trans_eq (Real.rpow_one u)
  linarith

omit [NeZero l] [NeZero l'] in
/-- The fifth power of `u` is below `u^κ` for `κ ≥ 65`. -/
private lemma pathResid_pow {u κ : ℝ} (hu : 1 ≤ u) (hκ : 65 ≤ κ) : u ^ (5 : ℕ) ≤ u ^ κ := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hu ?_
  push_cast
  linarith

omit [NeZero l] [NeZero l'] in
/-- The entries of a signed factorization `V diag(s) Vᵗ`, (32.3) [eq:L8]. -/
private lemma pathResid_entry {r : ℕ} (V : Matrix (Site l) (Fin r) ℝ) (s : Fin r → ℝ)
    (x z : Site l) : (V * diagonal s * Vᵀ) x z = ∑ i, V x i * s i * V z i := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]

omit [NeZero l] [NeZero l'] in
/-- A signed factorization `V diag(s) Vᵗ` is real symmetric, (32.3) [eq:L8]. -/
private lemma pathResid_sym_toC {r : ℕ} (V : Matrix (Site l) (Fin r) ℝ) (s : Fin r → ℝ) :
    RealSym (toC (V * diagonal s * Vᵀ)) := by
  have hs : (V * diagonal s * Vᵀ)ᵀ = V * diagonal s * Vᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  refine ⟨?_, fun x z => Complex.ofReal_im _⟩
  ext x z
  rw [conjTranspose_apply]
  refine (Complex.conj_ofReal _).trans (congrArg Complex.ofReal ?_)
  exact congrFun (congrFun hs x) z

omit [NeZero l] [NeZero l'] in
/-- A finite sum of real symmetric matrices is real symmetric. -/
private lemma pathResid_sym_sum {α : Type*} (s : Finset α)
    (f : α → Matrix (Site l) (Site l) ℂ) (h : ∀ i ∈ s, RealSym (f i)) :
    RealSym (∑ i ∈ s, f i) := by
  refine Finset.sum_induction f RealSym (fun A B hA hB => ⟨hA.1.add hB.1, fun x z => ?_⟩)
    ⟨isHermitian_zero, fun _ _ => Complex.zero_im⟩ h
  rw [Matrix.add_apply, Complex.add_im, hA.2, hB.2, add_zero]

omit [NeZero l'] in
/-- The rows of `V diag(s) Vᵗ` with `|s| ≤ 1` and `‖Vw‖₁² ≤ t‖w‖²` have first norm at most `t`,
(32.3) [eq:L8]. -/
private lemma pathResid_row {r : ℕ} (V : Matrix (Site l) (Fin r) ℝ) (s : Fin r → ℝ)
    (hs : ∀ i, |s i| ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ w : Fin r → ℝ, (∑ x, |(V *ᵥ w) x|) ^ 2 ≤ t * ∑ i, w i ^ 2) (x : Site l) :
    ∑ z, ‖toC (V * diagonal s * Vᵀ) x z‖ ≤ t := by
  have hS : ∑ i, V x i ^ 2 ≤ t := by
    have h0 : 0 ≤ ∑ i, V x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : (V *ᵥ fun i => V x i) x = ∑ i, V x i ^ 2 := by
      simp only [mulVec, dotProduct, sq]
    have h1 : ∑ i, V x i ^ 2 ≤ ∑ y, |(V *ᵥ fun i => V x i) y| := by
      refine le_trans ?_ (Finset.single_le_sum (fun y _ => abs_nonneg _) (Finset.mem_univ x))
      rw [e, abs_of_nonneg h0]
    have h2 := (pow_le_pow_left₀ h0 h1 2).trans (hV _)
    rcases h0.eq_or_lt with h3 | h3
    · rw [← h3]
      exact ht
    · exact le_of_mul_le_mul_right (by rwa [sq] at h2) h3
  have hw : ∑ i, (s i * V x i) ^ 2 ≤ t := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hS
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hs i))
  have e : ∀ z, ‖toC (V * diagonal s * Vᵀ) x z‖ = |(V *ᵥ fun i => s i * V x i) z| := fun z => by
    have h1 : (V * diagonal s * Vᵀ) x z = (V *ᵥ fun i => s i * V x i) z := by
      rw [Matrix.mul_apply]
      simp only [mulVec, dotProduct, Matrix.mul_diagonal, transpose_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← h1]
    exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
  simp only [e]
  have h3 := (hV fun i => s i * V x i).trans (mul_le_mul_of_nonneg_left hw ht)
  rw [← sq] at h3
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) ht two_ne_zero).1 h3

omit [NeZero l'] in
/-- Columns indexed by a finite set, placed in the first of `N` columns, give a block with its
columns in the sense of (42.1) [eq:L35]. -/
private lemma pathResid_pad {N : ℕ} {Λ : Type} [Fintype Λ] (hN : Fintype.card Λ ≤ N) {M : ℝ}
    {F : Finset (Site l)} {R : Matrix (Site l) (Site l) ℂ} (col : Λ → Site l → ℝ) (sg : Λ → ℝ)
    (hsg : ∀ i, |sg i| ≤ 1) (hF : ∀ i x, col i x ≠ 0 → x ∈ F)
    (hM : ∑ i, (∑ x, |col i x|) ^ 2 ≤ M)
    (hR : ∀ x z, R x z = ((∑ i, col i x * sg i * col i z : ℝ) : ℂ)) :
    ∃ (W : Matrix (Site l) (Fin N) ℝ) (s : Fin N → ℝ),
      BlockCols M F R W s (Fintype.card Λ) := by
  classical
  obtain ⟨e, -⟩ : ∃ e : Fin (Fintype.card Λ) ≃ Λ, True := ⟨(Fintype.equivFin Λ).symm, trivial⟩
  obtain ⟨ι, hι, hιv⟩ : ∃ ι : Fin (Fintype.card Λ) → Fin N, Function.Injective ι ∧
      ∀ k, (ι k).val = k.val := ⟨Fin.castLE hN, Fin.castLE_injective hN, fun _ => rfl⟩
  obtain ⟨V, hV1, hV0⟩ : ∃ V : Fin N → Site l → ℝ, (∀ k, V (ι k) = col (e k)) ∧
      ∀ i, i ∉ Set.range ι → V i = 0 :=
    ⟨Function.extend ι (fun k => col (e k)) 0, fun k => hι.extend_apply _ _ k,
      fun i hi => Function.extend_apply' _ _ _ hi⟩
  obtain ⟨s, hs1, hs0⟩ : ∃ s : Fin N → ℝ, (∀ k, s (ι k) = sg (e k)) ∧
      ∀ i, i ∉ Set.range ι → s i = 0 :=
    ⟨Function.extend ι (fun k => sg (e k)) 0, fun k => hι.extend_apply _ _ k,
      fun i hi => Function.extend_apply' _ _ _ hi⟩
  have hsum : ∀ (f : Λ → ℝ) (g : Fin N → ℝ), (∀ i ∉ Set.range ι, g i = 0) →
      (∀ k, g (ι k) = f (e k)) → ∑ i, g i = ∑ a, f a := fun f g h0 h1 => by
    rw [← Fintype.sum_of_injective ι hι (fun k => f (e k)) g h0 fun k => (h1 k).symm]
    exact e.sum_comp f
  refine ⟨Matrix.of fun x i => V i x, s, ⟨?_, fun i => ?_, fun x i hx => ?_, ?_,
    fun i hi x => ?_⟩⟩
  · ext x z
    rw [hR]
    refine congrArg Complex.ofReal ?_
    rw [pathResid_entry]
    simp only [of_apply]
    refine (hsum _ _ (fun i hi => ?_) fun k => ?_).symm
    · rw [hs0 i hi, mul_zero, zero_mul]
    · rw [hV1, hs1]
  · by_cases hi : i ∈ Set.range ι
    · obtain ⟨k, rfl⟩ := hi
      rw [hs1]
      exact hsg _
    · rw [hs0 i hi, abs_zero]
      exact zero_le_one
  · rw [of_apply] at hx
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨k, rfl⟩ := hi
      rw [hV1] at hx
      exact hF _ _ hx
    · rw [hV0 i hi] at hx
      exact absurd rfl hx
  · simp only [of_apply]
    refine (hsum (fun a => (∑ x, |col a x|) ^ 2) (fun i => (∑ x, |V i x|) ^ 2) (fun i hi => ?_)
      fun k => ?_).trans_le hM
    · simp [hV0 i hi]
    · rw [hV1]
  · have h : i ∉ Set.range ι := by
      rintro ⟨k, rfl⟩
      rw [hιv] at hi
      exact absurd k.isLt (not_lt.2 hi)
    rw [of_apply, hV0 i h, Pi.zero_apply]

omit [NeZero l] [NeZero l'] in
/-- The sum of the bounds `Kb/Y` over stages and tiles, from the sum of the charges `b`,
(32.3) [eq:L8]. -/
private lemma pathResid_weights {ι κ' : Type*} (s : Finset ι) (t : Finset κ') (b : ι → κ' → ℝ)
    {K Y B : ℝ} (hK : 0 ≤ K) (hY : 1 / 8 ≤ Y) (hb : ∀ i j, 0 ≤ b i j)
    (hB : ∑ i ∈ s, ∑ j ∈ t, b i j ≤ B) : ∑ i ∈ s, ∑ j ∈ t, K * b i j / Y ≤ 8 * K * B := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ t, b i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hb i j
  have e : ∑ i ∈ s, ∑ j ∈ t, K * b i j / Y = K / Y * ∑ i ∈ s, ∑ j ∈ t, b i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hY0 : 0 < Y := lt_of_lt_of_le (by norm_num) hY
  have h1 : K / Y ≤ 8 * K := by
    rw [div_le_iff₀ hY0]
    nlinarith [mul_le_mul_of_nonneg_left hY hK]
  rw [e]
  exact (mul_le_mul_of_nonneg_right h1 h0).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))

/-! ### The tiles of a selection -/

/-- A site is in the region of a supertile if it lies above one of its fine tiles, §33.1
[sub:hybrid-1]. -/
private lemma pathResid_above (D : PathSel l l' n Ωs) [NeZero D.W.q]
    {a : TileIndex D.W.q D.W.q} {b : Assign.Tl D.W.k} {x : Site l}
    (hb : InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b) (hx : D.W.Above b x) : x ∈ D.reg a := by
  classical
  unfold PathSel.reg
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, Finset.mem_singleton_self _, b, hb, hx⟩

/-- A site of the region of a supertile lies above one of its fine tiles, §33.1
[sub:hybrid-1]. -/
private lemma pathResid_tile (D : PathSel l l' n Ωs) [NeZero D.W.q]
    {a : TileIndex D.W.q D.W.q} {x : Site l} (hx : x ∈ D.reg a) :
    ∃ b, InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b ∧ D.W.Above b x := by
  classical
  unfold PathSel.reg at hx
  obtain ⟨A, hA, b, hb, hx⟩ := (Finset.mem_filter.1 hx).2
  rw [Finset.mem_singleton] at hA
  exact ⟨b, hA ▸ hb, hx⟩

/-- The regions of different supertiles are disjoint, §33.2 [sub:hybrid-2]. -/
private lemma pathResid_reg_unique (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar}
    {c : SelConst} (hD : D.SelOk H c) {a a' : TileIndex D.W.q D.W.q} {x : Site l}
    (h : x ∈ D.reg a) (h' : x ∈ D.reg a') : a = a' := by
  obtain ⟨b, hb, hx⟩ := pathResid_tile D h
  obtain ⟨b', hb', hx'⟩ := pathResid_tile D h'
  obtain rfl := ((hybrid_tiles hD.geom hD.sel.charge.super).1 x).unique hx hx'
  exact (tileIdx D.W.q).symm.injective ((hD.sel.charge.super b).unique hb hb')

/-! ### The blocks and the charges on the event -/

/-- The block of a supertile on the event is the sum over its unmarked fine tiles, (33.1)
[eq:L11]. -/
private lemma pathResid_blk (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ D.A) (a : TileIndex D.W.q D.W.q) :
    ∃ U : Finset (Assign.Tl D.W.k), (∀ b, b ∈ U ↔
        b ∉ D.msk H ω ∧ InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b) ∧
      D.blk H ω a = ∑ b ∈ U, ∑ j, liftMat D.W.a₀ (D.W.Bl ω j b) := by
  classical
  refine ⟨Finset.univ.filter fun b => b ∉ D.msk H ω ∧
    InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b, fun b => by simp, ?_⟩
  unfold PathSel.blk
  rw [ite_eq_left hω]

/-- The block of a supertile is zero off the event. -/
private lemma pathResid_blk_off (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar)
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∉ D.A) (a : TileIndex D.W.q D.W.q) :
    D.blk H ω a = 0 := by
  classical
  unfold PathSel.blk
  exact ite_eq_right hω

omit [NeZero l] [NeZero l'] in
/-- On the event the charges of the path are those of the selection, (32.4) [eq:L9]. -/
private lemma pathResid_ch (D : PathSel l l' n Ωs) [NeZero D.W.q]
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ D.A) : D.ch ω = D.W.chg ω := by
  classical
  funext a
  exact ite_eq_left hω

omit [NeZero l] [NeZero l'] in
/-- The charges of the path are zero off the event. -/
private lemma pathResid_ch_off (D : PathSel l l' n Ωs) [NeZero D.W.q]
    {ω : GridSpace (Site l) n Ωs} (hω : ω ∉ D.A) (a : TileIndex D.W.q D.W.q) : D.ch ω a = 0 := by
  classical
  exact ite_eq_right hω

/-- The endpoint charges are nonnegative, (32.4) [eq:L9]. -/
private lemma pathResid_bp (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar} {c : SelConst}
    (hD : D.SelOk H c) (hu : 1 ≤ H.u) (ω : GridSpace (Site l) n Ωs) (j : Fin D.W.nl)
    (b : Assign.Tl D.W.k) : 0 ≤ D.W.bp ω j b := by
  have h0 : 0 ≤ selAct D.W.u := by
    unfold selAct
    exact Real.rpow_nonneg (by rw [hD.host.1]; linarith) _
  rcases hD.sel.charge.floor ω j b with h | h
  · exact h.ge
  · exact h0.trans h.le

/-- On the event the endpoint charges of the fine tiles of a supertile sum to at most its charge,
which is at most `a_cap u`, §32.4 [sub:admission-5]. -/
private lemma pathResid_charge (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar} {c : SelConst}
    (hD : D.SelOk H c) (hu : 1 ≤ H.u) {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ D.A)
    (a : TileIndex D.W.q D.W.q) (U : Finset (Assign.Tl D.W.k))
    (hU : ∀ b ∈ U, InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b) :
    ∑ b ∈ U, ∑ j, D.W.bp ω j b ≤ D.ch ω a ∧ D.ch ω a ≤ |c.acap| * H.u := by
  classical
  have e : D.ch ω a = D.W.BA ω ((tileIdx D.W.q).symm a) := by
    rw [pathResid_ch D hω]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e, hD.sel.charge.sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, hU b hb⟩) fun b _ _ => ?_
    exact Finset.sum_nonneg fun j _ => pathResid_bp D hD hu ω j b
  · rw [e]
    refine (hD.sel.charge.cap ω (hD.event.1 hω) _).trans ?_
    rw [hD.host.1]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)

/-- The charges of the path are nonnegative, (32.4) [eq:L9]. -/
private lemma pathResid_ch_nonneg (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar}
    {c : SelConst} (hD : D.SelOk H c) (hu : 1 ≤ H.u) (ω : GridSpace (Site l) n Ωs)
    (a : TileIndex D.W.q D.W.q) : 0 ≤ D.ch ω a := by
  by_cases hω : ω ∈ D.A
  · have h := (pathResid_charge D hD hu hω a ∅ (by simp)).1
    rwa [Finset.sum_empty] at h
  · exact (pathResid_ch_off D hω a).ge

/-- The factor form (32.3) [eq:L8] of a lifted block of one stage and one fine tile on the event,
with its rank rows. -/
private lemma pathResid_block (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar}
    {c : SelConst} (hD : D.SelOk H c) (hu : 1 ≤ H.u) {ω : GridSpace (Site l) n Ωs} (hω : ω ∈ D.A)
    (j : Fin D.W.nl) (b : Assign.Tl D.W.k) :
    ∃ (r : ℕ) (V : Matrix (Site l) (Fin r) ℝ) (sg : Fin r → ℝ), (∀ i, |sg i| ≤ 1) ∧
      liftMat D.W.a₀ (D.W.Bl ω j b) = toC (V * diagonal sg * Vᵀ) ∧
      (∀ x i, V x i ≠ 0 → D.W.Above b x) ∧
      (r : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * D.W.bp ω j b ∧
      (D.W.bp ω j b ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) →
        (r : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * D.W.bp ω j b) ∧
      ∀ w : Fin r → ℝ, (∑ x, |(V *ᵥ w) x|) ^ 2 ≤
        |c.C| * scaleD H.u ^ (bcExp + bjExp) * D.W.bp ω j b / D.W.m.im * ∑ i, w i ^ 2 := by
  have hu0 : 0 < H.u := by linarith
  have hbase : glueBase D.W.u = scaleD H.u := by
    rw [hD.host.1]
    exact (act_floor hu0).2
  obtain ⟨r, V, sg, hsg, hE, htile, -, -, h1, h2, h3⟩ :=
    hybrid_factor hD.sel.resid hD.geom.map.onto (hD.event.1 hω) j b
  rw [hbase] at h1 h2 h3
  rw [hD.host.1] at h2
  refine ⟨r, V, sg, fun i => ?_, hE, htile, h1, h2, fun w => (h3 w).trans ?_⟩
  · rcases hsg i with h | h <;> rw [h] <;> norm_num
  have hY : 0 < D.W.m.im := lt_of_lt_of_le (by norm_num) hD.center
  have hb := pathResid_bp D hD hu ω j b
  have hs : 0 ≤ scaleD H.u := by
    unfold scaleD
    exact Real.rpow_nonneg hu0.le _
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hY.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hs _)) hb

/-! ### Measurability -/

/-- The blocks and the diagonals are functions of the past of `s_w`, §33.6 [sub:hybrid-6]. -/
private lemma pathResid_meas (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar) {c : SelConst}
    (hD : D.SelOk H c) :
    (∀ a, Measurable[gridPast (D.nd 0)] fun ω => D.blk H ω a) ∧
      ∀ a, Measurable[gridPast (D.nd 0)] fun ω => D.dg H ω a := by
  classical
  have hA0 : MeasurableSet[gridPast (D.nd 0)] D.A := hD.event.2.1
  have hBl : ∀ j b, Measurable[gridPast (D.nd 0)] fun ω => D.W.Bl ω j b := hD.sel.meas.2.1
  have hrm : ∀ j, Measurable[gridPast (D.nd 0)] fun ω => D.W.r ω j := hD.sel.meas.2.2.1
  have hBA : ∀ A, Measurable[gridPast (D.nd 0)] fun ω => D.W.BA ω A := hD.sel.meas.2.2.2.2.2
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (D.nd 0)
  have hA : MeasurableSet D.A := hA0
  have hm : ∀ M : Finset (Assign.Tl D.W.k), MeasurableSet {ω | D.msk H ω = M} :=
    mask_measurable D.W (schedLevels H.u D.τ) hBA
  refine ⟨fun a => measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun z => ?_,
    fun a => measurable_pi_iff.2 fun x => ?_⟩
  · have e : (fun ω => D.blk H ω a x z) = fun ω => if ω ∈ D.A then
        ∑ M : Finset (Assign.Tl D.W.k), (if D.msk H ω = M then
          ∑ b ∈ Finset.univ.filter fun b => b ∉ M ∧
            InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b,
          ∑ j, liftMat D.W.a₀ (D.W.Bl ω j b) x z else 0) else 0 := by
      funext ω
      by_cases hω : ω ∈ D.A
      · obtain ⟨U, hU, h⟩ := pathResid_blk D H hω a
        rw [ite_eq_left hω, h, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
        simp only [Matrix.sum_apply]
        exact Finset.sum_congr (by ext b; simp [hU]) fun _ _ => rfl
      · rw [ite_eq_right hω, pathResid_blk_off D H hω a, Matrix.zero_apply]
    rw [e]
    refine Measurable.ite hA (Finset.measurable_sum _ fun M _ => Measurable.ite (hm M)
      (Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun j _ => ?_)
      measurable_const) measurable_const
    have hB : Measurable fun ω => D.W.Bl ω j b (fibreSite D.W.a₀ x) (fibreSite D.W.a₀ z) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (hBl j b))
    have e1 : (fun ω => liftMat D.W.a₀ (D.W.Bl ω j b) x z) = fun ω =>
        ((fibreCard D.W.a₀ (fibreSite D.W.a₀ x) : ℂ))⁻¹ *
          D.W.Bl ω j b (fibreSite D.W.a₀ x) (fibreSite D.W.a₀ z) *
            ((fibreCard D.W.a₀ (fibreSite D.W.a₀ z) : ℂ))⁻¹ := by
      funext ω
      simp only [liftMat, liftU, Matrix.mul_apply, transpose_apply, of_apply]
      simp [ite_mul, mul_ite]
    rw [e1]
    exact (hB.const_mul _).mul_const _
  · have e : (fun ω => D.dg H ω a x) = fun ω => if x ∈ D.reg a then
        (if ω ∈ D.A then ∑ M : Finset (Assign.Tl D.W.k),
          (if D.msk H ω = M then D.W.dPhys ω M x else 0) else 0) else 0 := by
      funext ω
      unfold PathSel.dg
      by_cases hx : x ∈ D.reg a
      · by_cases hω : ω ∈ D.A
        · rw [ite_eq_left ⟨hω, hx⟩, ite_eq_left hx, ite_eq_left hω, Finset.sum_ite_eq,
            ite_eq_left (Finset.mem_univ _)]
        · rw [ite_eq_right fun h => hω h.1, ite_eq_left hx, ite_eq_right hω]
      · rw [ite_eq_right fun h => hx h.2, ite_eq_right hx]
    rw [e]
    refine Measurable.ite (MeasurableSet.const _) (Measurable.ite hA
      (Finset.measurable_sum _ fun M _ => Measurable.ite (hm M) ?_ measurable_const)
      measurable_const) measurable_const
    unfold SelObj.dPhys liftDiag SelObj.dg
    exact (Measurable.ite (MeasurableSet.const _) (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply _).comp (hrm j)) measurable_const).div_const _

/-! ### The columns of the blocks -/

/-- The columns of the block of a supertile at one history: at most `D^{0.000016}` times the charge,
at most `D^{−0.00018}` times it for a charge at most `uD^{−0.0105}`, with squared first norms of sum
at most `u^κ`, (32.3) [eq:L8] and (42.1) [eq:L35]. -/
private lemma pathResid_cols (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar} {c : SelConst}
    (hD : D.SelOk H c) (hu : 1 ≤ H.u) {κ : ℝ} (hκ : 65 ≤ κ)
    (hK : 8 * |c.C| * c.acap ^ 2 ≤ H.u) (a : TileIndex D.W.q D.W.q)
    (ω : GridSpace (Site l) n Ωs) {N : ℕ}
    (hN : scaleD H.u ^ (0.000016 : ℝ) * (|c.acap| * H.u) ≤ N) :
    ∃ (r : ℕ) (W : Matrix (Site l) (Fin N) ℝ) (s : Fin N → ℝ),
      BlockCols (H.u ^ κ) (D.reg a) (D.blk H ω a) W s r ∧
      (r : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * D.ch ω a ∧
      (D.ch ω a ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) →
        (r : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * D.ch ω a) := by
  classical
  have hu0 : 0 < H.u := by linarith
  have hs0 : 0 ≤ scaleD H.u := by
    unfold scaleD
    exact Real.rpow_nonneg hu0.le _
  by_cases hω : ω ∈ D.A
  swap
  · refine ⟨0, 0, 0, ⟨?_, fun _ => ?_, fun x i h => absurd rfl h, ?_, fun _ _ _ => rfl⟩, ?_,
      fun _ => ?_⟩
    · rw [pathResid_blk_off D H hω a]
      ext x z
      simp [toC]
    · simp
    · simpa using Real.rpow_nonneg hu0.le _
    all_goals rw [pathResid_ch_off D hω a, mul_zero, Nat.cast_zero]
  obtain ⟨U, hU, hblk⟩ := pathResid_blk D H hω a
  choose r V sg hsg hE hsupp hr hr' hop using
    fun (j : Fin D.W.nl) (b : Assign.Tl D.W.k) => pathResid_block D hD hu hω j b
  obtain ⟨hB, hcap⟩ := pathResid_charge D hD hu hω a U fun b hb => ((hU b).1 hb).2
  have hch := pathResid_ch_nonneg D hD hu ω a
  have hbp := pathResid_bp D hD hu ω
  let Λ := Σ p : ↥(U ×ˢ (Finset.univ : Finset (Fin D.W.nl))), Fin (r p.val.2 p.val.1)
  have hsplit : ∀ g : (p : Assign.Tl D.W.k × Fin D.W.nl) → Fin (r p.2 p.1) → ℝ,
      ∑ i : Λ, g i.1.val i.2 = ∑ b ∈ U, ∑ j, ∑ i, g (b, j) i := fun g => by
    rw [Fintype.sum_sigma, Finset.sum_coe_sort (U ×ˢ Finset.univ) (fun p => ∑ i, g p i),
      Finset.sum_product]
  have hcard : (Fintype.card Λ : ℝ) = ∑ b ∈ U, ∑ j, (r j b : ℝ) := by
    simpa using hsplit fun _ _ => 1
  have hrow : ∀ e : ℝ, ∀ f : Fin D.W.nl → Assign.Tl D.W.k → ℕ,
      (∀ j, ∀ b ∈ U, (f j b : ℝ) ≤ scaleD H.u ^ e * D.W.bp ω j b) →
      ∑ b ∈ U, ∑ j, (f j b : ℝ) ≤ scaleD H.u ^ e * D.ch ω a := fun e f hf => by
    refine (Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun j _ => hf j b hb).trans ?_
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hs0 _)
  have h1 : (Fintype.card Λ : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * D.ch ω a :=
    hcard.trans_le (hrow _ r fun j b _ => hr j b)
  have h2 : D.ch ω a ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) →
      (Fintype.card Λ : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * D.ch ω a := fun hsm => by
    refine hcard.trans_le (hrow _ r fun j b hb => hr' j b (le_trans ?_ hsm))
    refine le_trans ?_ hB
    refine le_trans ?_ (Finset.single_le_sum
      (fun b _ => Finset.sum_nonneg fun j _ => hbp j b) hb)
    exact Finset.single_le_sum (fun j _ => hbp j b) (Finset.mem_univ j)
  have hNc : Fintype.card Λ ≤ N := by
    have h3 : (Fintype.card Λ : ℝ) ≤ N :=
      h1.trans ((mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg hs0 _)).trans hN)
    exact_mod_cast h3
  have hcols : ∑ i : Λ, (∑ x, |V i.1.val.2 i.1.val.1 x i.2|) ^ 2 ≤ H.u ^ κ := by
    have hY : 0 < D.W.m.im := lt_of_lt_of_le (by norm_num) hD.center
    have hK0 : 0 ≤ |c.C| * scaleD H.u ^ (bcExp + bjExp) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hs0 _)
    have hR0 : 0 ≤ scaleD H.u ^ (0.000016 : ℝ) * (|c.acap| * H.u) :=
      mul_nonneg (Real.rpow_nonneg hs0 _) (mul_nonneg (abs_nonneg _) hu0.le)
    have hrle : ∀ j, ∀ b ∈ U, (r j b : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * (|c.acap| * H.u) := by
      intro j b hb
      refine (hr j b).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs0 _))
      refine le_trans ?_ (hB.trans hcap)
      refine le_trans ?_ (Finset.single_le_sum
        (fun b _ => Finset.sum_nonneg fun j _ => hbp j b) hb)
      exact Finset.single_le_sum (fun j _ => hbp j b) (Finset.mem_univ j)
    rw [hsplit fun p i => (∑ x, |V p.2 p.1 x i|) ^ 2]
    calc ∑ b ∈ U, ∑ j, ∑ i, (∑ x, |V j b x i|) ^ 2
        ≤ ∑ b ∈ U, ∑ j, scaleD H.u ^ (0.000016 : ℝ) * (|c.acap| * H.u) *
            (|c.C| * scaleD H.u ^ (bcExp + bjExp) * D.W.bp ω j b / D.W.m.im) := by
          refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun j _ => ?_
          refine (factor_columns (V j b) (hop j b)).trans
            (mul_le_mul_of_nonneg_right (hrle j b hb) ?_)
          exact div_nonneg (mul_nonneg hK0 (hbp j b)) hY.le
      _ = scaleD H.u ^ (0.000016 : ℝ) * (|c.acap| * H.u) * ∑ b ∈ U, ∑ j,
            |c.C| * scaleD H.u ^ (bcExp + bjExp) * D.W.bp ω j b / D.W.m.im := by
          simp only [← Finset.mul_sum]
      _ ≤ scaleD H.u ^ (0.000016 : ℝ) * (|c.acap| * H.u) *
            (8 * (|c.C| * scaleD H.u ^ (bcExp + bjExp)) * (|c.acap| * H.u)) :=
          mul_le_mul_of_nonneg_left (pathResid_weights U Finset.univ (fun b j => D.W.bp ω j b)
            hK0 hD.center (fun b j => hbp j b) (hB.trans hcap)) hR0
      _ = 8 * |c.C| * c.acap ^ 2 * scaleD H.u ^ (bcExp + bjExp) * scaleD H.u ^ (0.000016 : ℝ) *
            H.u ^ 2 := by
          rw [← sq_abs c.acap]
          ring
      _ ≤ H.u * H.u * H.u * H.u ^ 2 := by
          have e1 : scaleD H.u ^ (bcExp + bjExp) ≤ H.u :=
            pathResid_scale hu (by unfold bcExp bjExp; norm_num)
          have e2 : scaleD H.u ^ (0.000016 : ℝ) ≤ H.u := pathResid_scale hu (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hK e1
            (Real.rpow_nonneg hs0 _) hu0.le) e2 (Real.rpow_nonneg hs0 _)
            (mul_nonneg hu0.le hu0.le)) (sq_nonneg _)
      _ = H.u ^ (5 : ℕ) := by ring
      _ ≤ H.u ^ κ := pathResid_pow hu hκ
  obtain ⟨W, s, hW⟩ := pathResid_pad hNc (F := D.reg a) (M := H.u ^ κ) (R := D.blk H ω a)
    (fun i x => V i.1.val.2 i.1.val.1 x i.2) (fun i => sg i.1.val.2 i.1.val.1 i.2)
    (fun i => hsg _ _ _) (fun i x h => by
      have hb := (Finset.mem_product.1 i.1.property).1
      exact pathResid_above D ((hU _).1 hb).2 (hsupp _ _ x _ h)) hcols fun x z => by
      rw [hsplit fun p i => V p.2 p.1 x i * sg p.2 p.1 i * V p.2 p.1 z i, hblk]
      simp only [Complex.ofReal_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hE]
      simp only [toC, map_apply, pathResid_entry, Complex.ofReal_sum]
  exact ⟨_, W, s, hW, h1, h2⟩

/-! ### The residuals -/

/-- The blocks and the diagonals: known at their nodes, real symmetric, supported on the supertile,
zero without a charge, and split by the static mask, (33.1) [eq:L11]. -/
theorem resid_split {Cd Cw κ : ℝ} (hκ : 65 ≤ κ) (c : SelConst) (hc : c.Cd = Cd) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar) (A₀ : ℝ) (𝒞 : SiteFam)
      (bad : Site l → Set (Site l → ℝ)) (F : BoxFam l (TileIndex D.W.q D.W.q))
      (lab : Finset (Fin D.nb)) (E : Set (Site l → ℝ)), u₀ ≤ H.u → D.SelOk H c →
      D.SiteOk H A₀ Cw 𝒞 bad F lab E →
      let Pe := fun ω a => pointDiag Finset.univ (D.site H ω) (D.bx.sum (D.dg H ω a))
      ((∀ a, Measurable[gridPast (D.nd 0)] fun ω => D.blk H ω a) ∧
        (∀ a, Measurable[gridPast (D.nd 0)] fun ω => D.dg H ω a) ∧
        ∀ a, Measurable[gridPast (D.nd 1)] fun ω => Pe ω a) ∧
      (∀ ω a, RealSym (D.blk H ω a) ∧ ∀ x, ∑ z, ‖D.blk H ω a x z‖ ≤ H.u ^ κ) ∧
      (∀ ω a, (∀ x z, D.blk H ω a x z ≠ 0 → x ∈ D.reg a ∧ z ∈ D.reg a) ∧
        (∀ x, D.dg H ω a x ≠ 0 ∨ Pe ω a x ≠ 0 → x ∈ D.reg a) ∧
        (D.ch ω a = 0 → D.blk H ω a = 0 ∧ D.dg H ω a = 0 ∧ Pe ω a = 0)) ∧
      ∀ ω a, (a ∈ markedTiles (schedLevels H.u D.τ) D.W.supDist (D.ch ω) → D.blk H ω a = 0) ∧
        (a ∉ markedTiles (schedLevels H.u D.τ) D.W.supDist (D.ch ω) →
          D.dg H ω a = 0 ∧ Pe ω a = 0) := by
  refine ⟨max 2 (8 * |c.C| * |c.acap|), le_max_left _ _, ?_⟩
  intro l l' n _ _ Ωs _ D _ H A₀ 𝒞 bad F lab E hu hD hS Pe
  have hu2 : 2 ≤ H.u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ H.u := by linarith
  have hu0 : 0 < H.u := by linarith
  have hK : 8 * |c.C| * |c.acap| ≤ H.u := (le_max_right _ _).trans hu
  have hs0 : 0 ≤ scaleD H.u := by
    unfold scaleD
    exact Real.rpow_nonneg hu0.le _
  have hPe0 : ∀ ω a, D.dg H ω a = 0 → Pe ω a = 0 := fun ω a h => by
    funext x
    simp [Pe, pointDiag, BoxFam.sum, h]
  have hPe : ∀ ω a x, Pe ω a x ≠ 0 → x ∈ D.reg a := fun ω a x h => by
    simp only [Pe, pointDiag] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hx : D.site H ω j = x
    swap
    · exact absurd (ite_eq_right hx) hj
    rw [ite_eq_left hx] at hj
    obtain ⟨y, hy, hdy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have hya : y ∈ D.reg a := by
      by_contra h0
      refine hdy ?_
      unfold PathSel.dg
      exact ite_eq_right fun h => h0 h.2
    obtain ⟨a', ha'⟩ := hS.out.boxes.tile j
    have e : a = a' := by
      by_contra hne
      exact Finset.disjoint_left.1 (hS.tiles.1.disjoint a a' hne) ((hS.tiles.2 a y).1 hya) (ha' hy)
    refine (hS.tiles.2 a x).2 (e ▸ ha' ?_)
    exact hx ▸ hS.out.site_mem ω j
  have hm := pathResid_meas D H hD
  refine ⟨⟨hm.1, hm.2, fun a => ?_⟩, fun ω a => ?_, fun ω a => ⟨fun x z hxz => ?_,
    fun x hx => ?_, fun h0 => ?_⟩, fun ω a => ?_⟩
  · have hdg1 : Measurable[gridPast (D.nd 1)] fun ω => D.dg H ω a :=
      (hm.2 a).mono (gridPast_mono hD.node.2.1.le) le_rfl
    have hsite : ∀ j x, MeasurableSet[gridPast (D.nd 1)] {ω | D.site H ω j = x} := fun j x =>
      hS.out.site_meas j (measurableSet_singleton x)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (D.nd 1)
    have hdg : Measurable fun ω => D.dg H ω a := hdg1
    refine measurable_pi_iff.2 fun x => ?_
    simp only [Pe, pointDiag]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite
      (hsite j x)
      (Finset.measurable_sum _ fun y _ => (measurable_pi_apply y).comp hdg) measurable_const
  · by_cases hω : ω ∈ D.A
    swap
    · rw [pathResid_blk_off D H hω a]
      refine ⟨⟨isHermitian_zero, fun _ _ => Complex.zero_im⟩, fun x => ?_⟩
      simpa using Real.rpow_nonneg hu0.le _
    obtain ⟨U, hU, h⟩ := pathResid_blk D H hω a
    choose r V sg hsg hE hsupp hr hr' hop using
      fun (j : Fin D.W.nl) (b : Assign.Tl D.W.k) => pathResid_block D hD hu1 hω j b
    obtain ⟨hB, hcap⟩ := pathResid_charge D hD hu1 hω a U fun b hb => ((hU b).1 hb).2
    have hbp := pathResid_bp D hD hu1 ω
    have hK0 : 0 ≤ |c.C| * scaleD H.u ^ (bcExp + bjExp) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hs0 _)
    have hY : 0 < D.W.m.im := lt_of_lt_of_le (by norm_num) hD.center
    refine ⟨?_, fun x => ?_⟩
    · rw [h]
      refine pathResid_sym_sum _ _ fun b _ => pathResid_sym_sum _ _ fun j _ => ?_
      rw [hE]
      exact pathResid_sym_toC _ _
    have hrow : ∀ b j, ∑ z, ‖liftMat D.W.a₀ (D.W.Bl ω j b) x z‖ ≤
        |c.C| * scaleD H.u ^ (bcExp + bjExp) * D.W.bp ω j b / D.W.m.im := fun b j => by
      rw [hE]
      exact pathResid_row _ _ (hsg j b) (div_nonneg (mul_nonneg hK0 (hbp j b)) hY.le)
        (hop j b) x
    calc ∑ z, ‖D.blk H ω a x z‖
        ≤ ∑ z, ∑ b ∈ U, ∑ j, ‖liftMat D.W.a₀ (D.W.Bl ω j b) x z‖ := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [h]
          simp only [Matrix.sum_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _)
      _ = ∑ b ∈ U, ∑ j, ∑ z, ‖liftMat D.W.a₀ (D.W.Bl ω j b) x z‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ ≤ ∑ b ∈ U, ∑ j, |c.C| * scaleD H.u ^ (bcExp + bjExp) * D.W.bp ω j b / D.W.m.im :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => hrow b j
      _ ≤ 8 * (|c.C| * scaleD H.u ^ (bcExp + bjExp)) * (|c.acap| * H.u) :=
          pathResid_weights U Finset.univ (fun b j => D.W.bp ω j b) hK0 hD.center
            (fun b j => hbp j b) (hB.trans hcap)
      _ = 8 * |c.C| * |c.acap| * scaleD H.u ^ (bcExp + bjExp) * H.u := by ring
      _ ≤ H.u * H.u * H.u := by
          have e1 : scaleD H.u ^ (bcExp + bjExp) ≤ H.u :=
            pathResid_scale hu1 (by unfold bcExp bjExp; norm_num)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hK e1 (Real.rpow_nonneg hs0 _) hu0.le) hu0.le
      _ = H.u ^ (3 : ℕ) := by ring
      _ ≤ H.u ^ (5 : ℕ) := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ H.u ^ κ := pathResid_pow hu1 hκ
  · by_cases hω : ω ∈ D.A
    swap
    · rw [pathResid_blk_off D H hω a] at hxz
      exact absurd rfl hxz
    obtain ⟨U, hU, h⟩ := pathResid_blk D H hω a
    rw [h] at hxz
    simp only [Matrix.sum_apply] at hxz
    obtain ⟨b, hb, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxz
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb'
    obtain ⟨r, V, sg, -, hE, hsupp, -⟩ := pathResid_block D hD hu1 hω j b
    rw [hE] at hj
    have hj' : (V * diagonal sg * Vᵀ) x z ≠ 0 := fun h0 => hj (by simp [toC, h0])
    rw [Matrix.mul_apply] at hj'
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
    rw [Matrix.mul_diagonal, transpose_apply] at hi
    exact ⟨pathResid_above D ((hU b).1 hb).2 (hsupp x i (left_ne_zero_of_mul
        (left_ne_zero_of_mul hi))),
      pathResid_above D ((hU b).1 hb).2 (hsupp z i (right_ne_zero_of_mul hi))⟩
  · rcases hx with hx | hx
    · by_contra h0
      refine hx ?_
      unfold PathSel.dg
      exact ite_eq_right fun h => h0 h.2
    · exact hPe ω a x hx
  · have hzero : D.blk H ω a = 0 ∧ D.dg H ω a = 0 := by
      by_cases hω : ω ∈ D.A
      swap
      · refine ⟨pathResid_blk_off D H hω a, funext fun x => ?_⟩
        unfold PathSel.dg
        exact ite_eq_right fun h => hω h.1
      have hbp : ∀ b, InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b → ∀ j,
          D.W.bp ω j b = 0 := fun b hb j => by
        have h1 := (pathResid_charge D hD hu1 hω a {b} (by simpa using hb)).1
        rw [Finset.sum_singleton, h0] at h1
        exact le_antisymm ((Finset.single_le_sum (fun i _ => pathResid_bp D hD hu1 ω i b)
          (Finset.mem_univ j)).trans h1) (pathResid_bp D hD hu1 ω j b)
      refine ⟨?_, funext fun x => ?_⟩
      · obtain ⟨U, hU, h⟩ := pathResid_blk D H hω a
        rw [h]
        refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun j _ => ?_
        rw [(hD.sel.resid.zero ω j b (hbp b ((hU b).1 hb).2 j)).1]
        simp [liftMat]
      · unfold PathSel.dg
        split_ifs with hx
        swap
        · rfl
        obtain ⟨b, hb, hab⟩ := pathResid_tile D hx.2
        have hr : ∀ j, D.W.r ω j (fibreSite D.W.a₀ x) = 0 := fun j =>
          (hD.sel.resid.zero ω j b (hbp b hb j)).2 _ hab
        simp [SelObj.dPhys, liftDiag, SelObj.dg, hr]
    exact ⟨hzero.1, hzero.2, hPe0 ω a hzero.2⟩
  · obtain ⟨C, hC⟩ : ∃ C, markedTiles (schedLevels H.u D.τ) D.W.supDist (D.ch ω) = C := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, D.msk H ω = M := ⟨_, rfl⟩
    have hmem : ∀ b, InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b → ω ∈ D.A →
        (b ∈ M ↔ a ∈ C) := fun b hb hω => by
      have h2 := (mask_mem D.W (schedLevels H.u D.τ) hD.sel.charge.super ω hb).1
      rw [Equiv.apply_symm_apply, ← pathResid_ch D hω, hC] at h2
      have e : D.msk H ω = D.W.mask (schedLevels H.u D.τ) ω := by
        unfold PathSel.msk
        exact Finset.ext fun _ => Iff.rfl
      rwa [← e, hM] at h2
    rw [hC]
    refine ⟨fun hmk => ?_, fun hmk => ?_⟩
    · by_cases hω : ω ∈ D.A
      swap
      · exact pathResid_blk_off D H hω a
      obtain ⟨U, hU, h⟩ := pathResid_blk D H hω a
      have hUe : U = ∅ := Finset.eq_empty_of_forall_notMem fun b hb => by
        obtain ⟨hb1, hb2⟩ := (hU b).1 hb
        rw [hM] at hb1
        exact hb1 ((hmem b hb2 hω).2 hmk)
      rw [h, hUe, Finset.sum_empty]
    · have hdg : D.dg H ω a = 0 := by
        funext x
        unfold PathSel.dg
        split_ifs with hx
        swap
        · rfl
        obtain ⟨b, hb, hab⟩ := pathResid_tile D hx.2
        rw [hM]
        refine (hybrid_dPhys_le D.W ω M x).2.2 fun a' ha' h' => ?_
        obtain rfl := ((hybrid_tiles hD.geom hD.sel.charge.super).1 x).unique h' hab
        exact hmk ((hmem _ hb hx.1).1 ha')
      exact ⟨hdg, hPe0 ω a hdg⟩

/-- The signed layers of every set of supertiles, (35.2) [eq:I2], and the ranks against the charges,
(31.2) [eq:R2] from (32.3) [eq:L8]. -/
theorem resid_rank {κ : ℝ} (hκ : 65 ≤ κ) (c : SelConst) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar), u₀ ≤ H.u → D.SelOk H c →
      (∀ ω (S : Finset (TileIndex D.W.q D.W.q)), ∃ (nl : ℕ) (cg : Fin nl → CellGrid l)
        (Bl : Fin nl → Matrix (Site l) (Site l) ℂ), SignedLayers H.h (H.u ^ κ) cg Bl ∧
          ∑ a ∈ S, D.blk H ω a = ∑ j, Bl j) ∧
      (∀ ω a, ((D.blk H ω a).rank : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * D.ch ω a ∧
        (D.ch ω a ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) →
          ((D.blk H ω a).rank : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * D.ch ω a)) ∧
      ∀ a, ∃ (N : ℕ) (W : GridSpace (Site l) n Ωs → Matrix (Site l) (Fin N) ℝ)
        (s : GridSpace (Site l) n Ωs → Fin N → ℝ) (r : GridSpace (Site l) n Ωs → ℕ),
        (Measurable[gridPast (D.nd 0)] W ∧ Measurable[gridPast (D.nd 0)] s ∧
          Measurable[gridPast (D.nd 0)] r) ∧ ∀ ω,
          BlockCols (H.u ^ κ) (D.reg a) (D.blk H ω a) (W ω) (s ω) (r ω) ∧
          (r ω : ℝ) ≤ scaleD H.u ^ (0.000016 : ℝ) * D.ch ω a ∧
          (D.ch ω a ≤ H.u * scaleD H.u ^ (-(0.0105 : ℝ)) →
            (r ω : ℝ) ≤ scaleD H.u ^ (-(0.00018 : ℝ)) * D.ch ω a) := by
  refine ⟨max 32 (8 * |c.C| * c.acap ^ 2),
    (by norm_num : (2 : ℝ) ≤ 32).trans (le_max_left _ _), ?_⟩
  intro l l' n _ _ Ωs _ D _ H hu hD
  have h32 : 32 ≤ H.u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ H.u := by linarith
  have hu0 : 0 < H.u := by linarith
  have hK : 8 * |c.C| * c.acap ^ 2 ≤ H.u := (le_max_right _ _).trans hu
  have hbase : glueBase D.W.u = scaleD H.u := by
    rw [hD.host.1]
    exact (act_floor hu0).2
  refine ⟨fun ω S => ?_, fun ω a => ?_, fun a => ?_⟩
  · by_cases hω : ω ∈ D.A
    swap
    · refine ⟨0, Fin.elim0, Fin.elim0, ⟨Real.one_le_rpow hu1 (by linarith),
        by simpa using Real.rpow_nonneg hu0.le _, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩, ?_⟩
      rw [Finset.sum_eq_zero fun a _ => pathResid_blk_off D H hω a, Fin.sum_univ_zero]
    classical
    obtain ⟨M, hM⟩ : ∃ M : Finset (Assign.Tl D.W.k), ∀ b, b ∈ M ↔ b ∈ D.msk H ω ∨
        ∀ a ∈ S, ¬ InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b :=
      ⟨D.msk H ω ∪ Finset.univ.filter fun b => ∀ a ∈ S,
        ¬ InSuper D.W.k D.W.q ((tileIdx D.W.q).symm a) b, fun b => by simp⟩
    have hL := lift_layers hD.geom.map hD.geom.tol (hD.sel.layers ω M)
    rw [hD.host.2.2, hD.host.1] at hL
    have hpar : (gluePar 1 (4 * c.acap)).κ = 64 := by
      unfold gluePar
      rfl
    rw [hpar] at hL
    have hK64 : 32 * H.u ^ (64 : ℝ) ≤ H.u ^ κ := by
      have h1 : H.u ^ (64 : ℝ) = H.u ^ (64 : ℕ) := by exact_mod_cast Real.rpow_natCast H.u 64
      have h2 : H.u ^ (65 : ℕ) ≤ H.u ^ κ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
      rw [h1]
      refine le_trans ?_ h2
      rw [pow_succ' H.u 64]
      exact mul_le_mul_of_nonneg_right h32 (pow_nonneg hu0.le _)
    have hmono : SignedLayers H.h (H.u ^ κ) (fun j => liftCells D.W.a₀ (D.W.cg j))
        fun j => liftMat D.W.a₀ (D.W.lay ω M j) :=
      ⟨hL.one_le.trans hK64, hL.layers.trans hK64, hL.real, hL.block, fun j v =>
        (hL.norm j v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (mul_nonneg (zero_le_one.trans hL.one_le) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hK64 (sq_nonneg _)) 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
        fun j I => (hL.rank j I).trans hK64, fun j x y h => (hL.range j x y h).trans hK64,
        fun j x m h1 h2 h3 => (hL.meet j x m h1 h2 h3).trans hK64⟩
    refine ⟨D.W.nl, _, _, hmono, ?_⟩
    choose U hU hblk using fun a => pathResid_blk D H hω a
    have hun : Finset.univ \ M = S.biUnion U := by
      ext b
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hM, Finset.mem_biUnion, hU, not_or,
        not_forall, not_not]
      exact ⟨fun ⟨h1, a, ha, h2⟩ => ⟨a, ha, h1, h2⟩, fun ⟨a, ha, h1, h2⟩ => ⟨h1, a, ha, h2⟩⟩
    have hdis : (S : Set (TileIndex D.W.q D.W.q)).PairwiseDisjoint U := fun a _ a' _ hne => by
      refine Finset.disjoint_left.2 fun b hb hb' => hne ((tileIdx D.W.q).symm.injective ?_)
      exact (hD.sel.charge.super b).unique ((hU a b).1 hb).2 ((hU a' b).1 hb').2
    have hlay : ∀ j, liftMat D.W.a₀ (D.W.lay ω M j) =
        ∑ b ∈ Finset.univ \ M, liftMat D.W.a₀ (D.W.Bl ω j b) := fun j => by
      unfold liftMat SelObj.lay
      rw [Matrix.mul_sum, Matrix.sum_mul]
    simp only [hlay, hun]
    rw [Finset.sum_comm, Finset.sum_biUnion hdis]
    exact Finset.sum_congr rfl fun a _ => hblk a
  · by_cases hω : ω ∈ D.A
    swap
    · rw [pathResid_blk_off D H hω a, pathResid_ch_off D hω a, Matrix.rank_zero]
      simp
    obtain ⟨U, hU, hblk⟩ := pathResid_blk D H hω a
    have hr := hybrid_rank hD.sel.resid hD.geom.map.onto (hD.event.1 hω)
      {(tileIdx D.W.q).symm a} (D.msk H ω)
    have eU : ∀ b, (b ∉ D.msk H ω ∧ ∃ A ∈ ({(tileIdx D.W.q).symm a} : Finset (Assign.Tl D.W.q)),
        InSuper D.W.k D.W.q A b) ↔ b ∈ U := fun b => by simp [hU]
    have hBS : D.W.BS ω {(tileIdx D.W.q).symm a} = D.ch ω a := by
      rw [SelObj.BS, Finset.sum_singleton, pathResid_ch D hω]
      rfl
    simp only [eU, Finset.filter_univ_mem, hbase, hBS, ← hblk] at hr
    rw [hD.host.1] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    refine ⟨h1.trans h2, fun hs => h1.trans (h3 fun b hb j => le_trans ?_ hs)⟩
    have h4 := (pathResid_charge D hD hu1 hω a {b} (by simpa using ((hU b).1 hb).2)).1
    rw [Finset.sum_singleton] at h4
    exact (Finset.single_le_sum (fun i _ => pathResid_bp D hD hu1 ω i b)
      (Finset.mem_univ j)).trans h4
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, scaleD H.u ^ (0.000016 : ℝ) * (|c.acap| * H.u) ≤ N :=
      ⟨_, Nat.le_ceil _⟩
    have hex := fun ω => pathResid_cols D hD hu1 hκ hK a ω hN
    obtain ⟨W, s, r, hm, h⟩ := factor_select (gridPast (D.nd 0)) N (H.u ^ κ) (D.reg a)
      ((pathResid_meas D H hD).1 a) fun ω =>
        let ⟨r, W, s, h, _⟩ := hex ω
        ⟨r, W, s, h⟩
    refine ⟨N, W, s, r, hm, fun ω => ?_⟩
    obtain ⟨r₀, W₀, s₀, h₀, h1, h2⟩ := hex ω
    have hle : (r ω : ℝ) ≤ r₀ := by exact_mod_cast (h ω).2 r₀ W₀ s₀ h₀
    exact ⟨(h ω).1, hle.trans h1, fun hs => hle.trans (h2 hs)⟩

/-- The diagonal of every set of supertiles: the local second norm (35.3) [eq:I3], the two norms
against the charge (33.2) [eq:L12], and the mass near a site on the sparse event, §35.1
[sub:compress-2]. -/
theorem resid_mass {κ cst : ℝ} (hκ : 3 ≤ κ) (hcs : 0 < cst ∧ cst ≤ 1) (c : SelConst)
    (hA : 1 ≤ c.A) (ha : 0 < c.acap) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar), u₀ ≤ H.u → H.T = cst * H.u →
      D.SelOk H c → ∀ ω (S : Finset (TileIndex D.W.q D.W.q)),
      LocalDiag H.h (H.u ^ κ) (fun x => ∑ a ∈ S, D.dg H ω a x) ∧
      (∑ x, |∑ a ∈ S, D.dg H ω a x| ≤ H.u ^ (0.025 : ℝ) * ∑ a ∈ S, D.ch ω a ∧
        ∑ x, (∑ a ∈ S, D.dg H ω a x) ^ 2 ≤ 2 * (H.h ^ 2 / H.u) * ∑ a ∈ S, D.ch ω a) ∧
      ∀ x : Site l, ∑ z with H.h * torusDist x z ≤ Real.exp (100 * insertTime H.u),
        |∑ a ∈ S, D.dg H ω a z| ≤ H.u ^ κ := by
  obtain ⟨u₁, -, H₁⟩ := sparse_mass (c.A - 1) c.acap cst (by linarith) ha hcs
  refine ⟨max (max u₁ 2) (max (128 * c.acap) (8 ^ (250 : ℕ))),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro l l' n _ _ Ωs _ D _ H hu hT hD ω S
  classical
  simp only [max_le_iff] at hu
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hu
  have hu1 : 1 ≤ H.u := by linarith
  have hu0 : 0 < H.u := by linarith
  have hWu : D.W.u = H.u := hD.host.1
  have hWh : D.W.h = H.h := hD.host.2.2
  have hκu : H.u ≤ H.u ^ κ := Real.self_le_rpow_of_one_le hu1 (by linarith)
  obtain ⟨e, he⟩ : ∃ e : Site l → ℝ, e = fun x => ∑ a ∈ S, D.dg H ω a x := ⟨_, rfl⟩
  have hev : ∀ x, ∑ a ∈ S, D.dg H ω a x = e x := fun x => (congrFun he x).symm
  simp only [hev]
  have hdg : ∀ a x, x ∉ D.reg a → D.dg H ω a x = 0 := fun a x h => by
    unfold PathSel.dg
    exact ite_eq_right fun h' => h h'.2
  have hval : ∀ x, e x ≠ 0 → ∃ a ∈ S, x ∈ D.reg a ∧ ω ∈ D.A ∧
      e x = D.W.dPhys ω (D.msk H ω) x := fun x h => by
    rw [← hev] at h
    obtain ⟨a, haS, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hx : ω ∈ D.A ∧ x ∈ D.reg a := by
      by_contra h0
      refine h' ?_
      unfold PathSel.dg
      exact ite_eq_right h0
    refine ⟨a, haS, hx.2, hx.1, ?_⟩
    rw [← hev, Finset.sum_eq_single a (fun a' _ hne => hdg a' x fun h'' =>
      hne (pathResid_reg_unique D hD h'' hx.2)) fun h'' => absurd haS h'']
    unfold PathSel.dg
    exact ite_eq_left hx
  have habs : ∀ x, |e x| ≤ D.W.dAbs ω x := fun x => by
    by_cases h : e x = 0
    · rw [h, abs_zero]
      exact (hybrid_dPhys_le D.W ω (D.msk H ω) x).1
    obtain ⟨_, -, -, -, h2⟩ := hval x h
    rw [h2]
    exact (hybrid_dPhys_le D.W ω (D.msk H ω) x).2.1
  by_cases hω : ω ∈ D.A
  swap
  · have h0 : ∀ x, e x = 0 := fun x => by
      by_contra h
      obtain ⟨_, -, -, h1, -⟩ := hval x h
      exact hω h1
    have hch : ∑ a ∈ S, D.ch ω a = 0 :=
      Finset.sum_eq_zero fun a _ => pathResid_ch_off D hω a
    refine ⟨fun x m _ _ _ => ?_, ?_, fun x => ?_⟩
    · simpa [h0] using mul_nonneg (Real.rpow_nonneg hu0.le κ) (sq_nonneg H.h)
    · rw [hch]
      simp [h0]
    · simpa [h0] using Real.rpow_nonneg hu0.le κ
  have hωA : ω ∈ D.W.A := hD.event.1 hω
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (Assign.Tl D.W.q), S' = S.map (tileIdx D.W.q).symm.toEmbedding :=
    ⟨_, rfl⟩
  have hBS : D.W.BS ω S' = ∑ a ∈ S, D.ch ω a := by
    rw [SelObj.BS, hS', Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => by
      rw [pathResid_ch D hω]
      rfl
  have hBS0 : 0 ≤ D.W.BS ω S' :=
    hBS.symm ▸ Finset.sum_nonneg fun a _ => pathResid_ch_nonneg D hD hu1 ω a
  have hsupp : ∀ x, e x ≠ 0 → D.W.AboveSet S' x := fun x h => by
    obtain ⟨a, haS, hx, -, -⟩ := hval x h
    obtain ⟨b, hb, hab⟩ := pathResid_tile D hx
    refine ⟨(tileIdx D.W.q).symm a, ?_, b, hb, hab⟩
    rw [hS']
    exact Finset.mem_map_of_mem _ haS
  have hsum : ∀ f : Site l → ℝ, (∀ x, f x ≠ 0 → e x ≠ 0) →
      ∑ x, f x = ∑ x ∈ Finset.univ.filter (D.W.AboveSet S'), f x := fun f h =>
    (Finset.sum_filter_of_ne fun x _ hx => hsupp x (h x hx)).symm
  have hab := hybrid_abs hD.geom hD.sel.resid (hWu.symm ▸ hu0) hωA S'
  obtain ⟨-, hab1, -, hab2⟩ := hab
  refine ⟨?_, ⟨?_, ?_⟩, fun x => ?_⟩
  · have hloc := (hybrid_local hD.geom hD.sel.resid hD.sel.charge.super (hWu.symm ▸ hu0) ha.le hωA
      (hD.sel.charge.cap ω hωA)).2.2 e habs
    rw [hWh] at hloc
    intro x m h1 h2 h3
    refine (hloc x m h1 h2 h3).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact g3.trans hκu
  · have hbase : glueBase D.W.u ^ bjExp = H.u ^ (1 / 10000 * bjExp) := by
      rw [hWu]
      unfold glueBase
      rw [← Real.rpow_mul hu0.le]
    have h8 : (8 : ℝ) ≤ H.u ^ (0.004 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) g4 (show (0 : ℝ) ≤ 0.004 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
      norm_num at h ⊢
      exact h
    have hinv : D.W.m.im⁻¹ ≤ 8 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) hD.center
      norm_num at this ⊢
      exact this
    have hpow : 8 * H.u ^ (0.02 : ℝ) * H.u ^ (1 / 10000 * bjExp) ≤ H.u ^ (0.025 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8
        (Real.rpow_nonneg hu0.le _)) (Real.rpow_nonneg hu0.le _)).trans ?_
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by unfold bjExp; norm_num)
    rw [hsum (fun x => |e x|) fun x h => abs_ne_zero.1 h, ← hBS]
    refine (Finset.sum_le_sum fun x _ => habs x).trans (hab1.trans
      (mul_le_mul_of_nonneg_right ?_ hBS0))
    rw [hbase, hWu]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv
      (Real.rpow_nonneg hu0.le _)) (Real.rpow_nonneg hu0.le _)).trans hpow
  · rw [hsum (fun x => e x ^ 2) fun x h => ne_zero_pow two_ne_zero h, ← hBS]
    refine (Finset.sum_le_sum fun x _ => sq_le_sq' (abs_le.1 (habs x)).1
      (abs_le.1 (habs x)).2).trans (hab2.trans (mul_le_mul_of_nonneg_right ?_ hBS0))
    rw [hWu, hWh]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) hu0.le)
    have := hD.geom.tol
    linarith
  · have hsp := hD.event.2.2 ω hω
    rw [← hWu] at hsp
    have h := (H₁ (GridSpace (Site l) n Ωs) (gridMeasure D.P) l l' (H.u ^ c.Cd) H.T c.C
      (Real.exp (100 * insertTime H.u)) D.W (hWu.symm ▸ g1) (hWu.symm ▸ hT) hD.geom hD.sel.charge
      hD.sel.resid hD.center ω hωA (hWu ▸ hsp) e habs x).1
    rw [hWh, hWu] at h
    refine h.trans (Real.rpow_le_rpow_of_exponent_le hu1 ?_)
    norm_num
    linarith

/-- The change of the diagonal of every set of supertiles follows the rule (35.4) [eq:I4]: the
point sums on the boxes are additive in the diagonal. -/
theorem resid_jump (D : PathSel l l' n Ωs) [NeZero D.W.q] {H : HostPar} {A₀ Cw : ℝ} {𝒞 : SiteFam}
    {bad : Site l → Set (Site l → ℝ)} {F : BoxFam l (TileIndex D.W.q D.W.q)}
    {lab : Finset (Fin D.nb)} {E : Set (Site l → ℝ)} (hS : D.SiteOk H A₀ Cw 𝒞 bad F lab E)
    (ω : GridSpace (Site l) n Ωs) (S : Finset (TileIndex D.W.q D.W.q)) :
    JumpRule H.h (listCost H.u) (sizeCut H.u) (fun x => ∑ a ∈ S, D.dg H ω a x)
      fun x => ∑ a ∈ S, pointDiag Finset.univ (D.site H ω) (D.bx.sum (D.dg H ω a)) x := by
  have h := boxes_rule hS.out.boxes (p := D.site H ω) (hS.out.site_mem ω)
    fun x => ∑ a ∈ S, D.dg H ω a x
  have e : (fun x => ∑ a ∈ S, pointDiag Finset.univ (D.site H ω) (D.bx.sum (D.dg H ω a)) x) =
      pointDiag Finset.univ (D.site H ω) (D.bx.sum fun x => ∑ a ∈ S, D.dg H ω a x) := by
    funext x
    unfold pointDiag BoxFam.sum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hx
    · rw [Finset.sum_comm]
    · simp
  rw [e]
  exact h

/-- **The residuals of the path**, the field of `AsmPath.Ok` on the residuals. -/
theorem path_resid {Cd Cw κ cst : ℝ} (hκ : 65 ≤ κ) (hcs : 0 < cst ∧ cst ≤ 1) (c : SelConst)
    (hc : c.Cd = Cd) (hA : 1 ≤ c.A) (ha : 0 < c.acap) : ∃ u₀ : ℝ, 2 ≤ u₀ ∧
    ∀ (l l' n : ℕ) [NeZero l] [NeZero l'] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (D : PathSel l l' n Ωs) [NeZero D.W.q] (H : HostPar) (A₀ : ℝ) (𝒞 : SiteFam)
      (bad : Site l → Set (Site l → ℝ)) (F : BoxFam l (TileIndex D.W.q D.W.q))
      (lab : Finset (Fin D.nb)) (E : Set (Site l → ℝ)) (dm : ℕ → ℕ)
      (V : ∀ s : ListIx l, GridSpace (Site l) n Ωs → Matrix (Fin s.1) (Fin (dm s.1)) ℝ),
      u₀ ≤ H.u → H.T = cst * H.u → D.SelOk H c → D.SiteOk H A₀ Cw 𝒞 bad F lab E →
      (D.path H dm V).Resid H κ := by
  obtain ⟨u₁, h1, H₁⟩ := resid_split (Cw := Cw) hκ c hc
  obtain ⟨u₂, -, H₂⟩ := resid_rank hκ c
  obtain ⟨u₃, -, H₃⟩ := resid_mass (κ := κ) (by linarith) hcs c hA ha
  refine ⟨max u₁ (max u₂ u₃), h1.trans (le_max_left _ _), ?_⟩
  intro l l' n _ _ Ωs _ D _ H A₀ 𝒞 bad F lab E dm V hu hT hD hS
  simp only [max_le_iff] at hu
  obtain ⟨m1, m2, m3, m4⟩ := H₁ l l' n Ωs D H A₀ 𝒞 bad F lab E hu.1 hD hS
  obtain ⟨r1, r2, r3⟩ := H₂ l l' n Ωs D H hu.2.1 hD
  have hm := H₃ l l' n Ωs D H hu.2.2 hT hD
  exact
    { meas := m1
      real := m2
      supp := m3
      split := m4
      layers := r1
      rank := r2
      factor := r3
      localSq := fun ω S => (hm ω S).1
      mass := fun ω S => (hm ω S).2.1
      near := fun ω S => (hm ω S).2.2
      jump := fun ω S => resid_jump D hS ω S }

end AndersonEdge
