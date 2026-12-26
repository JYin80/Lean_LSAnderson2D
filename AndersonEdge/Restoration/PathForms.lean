module

public import AndersonEdge.Assembly.PathRows
public import AndersonEdge.Native.Event
public import AndersonEdge.Restoration.Level

/-!
# The changes of the operator on the path

(42.2) [eq:L36] and the fields of a return that say that the operator on the path is a polynomial
change of the hopping: the native potential, the residuals that are outstanding, those that are
restored together, and those of one part.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Spatial
open Anderson2D.Forest AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

/-- The power `u^p` bounds all changes of the operator on the paths with the power `u^κ`: the
operator of a leg with the native potential at a node, on the event of the native potential; the sum
of the restored parts; and one part of polynomial number and charge, with the absolute sum of its
entries, (42.2) [eq:L36]. -/
def PathForms (κ p : ℝ) : Prop :=
  0 < p ∧ ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt]
    (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs)
    (A₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam), u₀ ≤ H.u → Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
    RestartScale l H.u H.h (4 - H.d) → ∀ m, 1 ≤ m → m ≤ lastLevel → ∀ ω : GridSpace (Site l) n Ωs,
      (ω ∈ natEvent Q.g (1 / H.u) H.h (max 3 κ) H.u Q.n₀ → ∀ j, Q.n₀ ≤ j → j ≤ n →
        FormChange (respHam' (Q.op K H m ω) (nodePt Q.g H.u Q.n₀ j ω).1 - Anderson2D.hopping l)
          (H.u ^ p) (-(2 * Real.log H.h))) ∧
      FormChange (tilePt (Q.R 1 ω) (Q.gone K H m ω)) (H.u ^ p) (-(2 * Real.log H.h)) ∧
      ∀ S ∈ Q.goneParts K H m ω, (S.card : ℝ) ≤ H.u → ∑ x ∈ S, Q.B ω x ≤ H.u ^ (1.004 : ℝ) →
        PatchChange (tilePt (Q.R 1 ω) S) (tileReg Q.Fa S) (H.u ^ p) (-(2 * Real.log H.h))

/-! ### The two diagonals -/

/-- A larger coefficient of the mass keeps the form bound of (22.3) [eq:G29]. -/
private lemma pathForms_potForm_mono {l : ℕ} [NeZero l] {a b : ℝ} {Z : Site l → ℝ} (h : a ≤ b)
    (hZ : PotForm a Z) : PotForm b Z := fun f => (hZ f).trans (by gcongr)

/-- The form bound of (22.3) [eq:G29] holds for `−Z` if it holds for `Z`. -/
private lemma pathForms_neg {l : ℕ} [NeZero l] {κ : ℝ} {Z : Site l → ℝ} (h : PotForm κ Z) :
    PotForm κ fun x => -Z x := by
  intro f
  simp only [neg_mul, Finset.sum_neg_distrib, abs_neg]
  exact h f

/-- Two potentials with one eighth of the form of `4 − A` each add up to one with one quarter. -/
private lemma pathForms_add {l : ℕ} [NeZero l] {K₁ K₂ : ℝ} {Z W : Site l → ℝ}
    (hZ : PotForm (2 * K₁) fun x => 2 * Z x) (hW : PotForm (2 * K₂) fun x => 2 * W x) :
    PotForm (K₁ + K₂) fun x => Z x + W x := by
  intro f
  have h1 := hZ f
  have h2 := hW f
  simp only [mul_assoc, ← Finset.mul_sum, abs_mul, abs_two] at h1 h2
  simp only [add_mul, Finset.sum_add_distrib]
  have h3 := abs_add_le (∑ x, Z x * ‖f x‖ ^ 2) (∑ x, W x * ‖f x‖ ^ 2)
  linarith

/-- The squared `H¹` norm of a point mass is at most nine for a mesh at most one. -/
private lemma pathForms_h1_single {l : ℕ} [NeZero l] {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (x : Site l) : AndersonEdge.Annular.h1Sq h (Pi.single x (1 : ℂ)) ≤ 9 := by
  have hone : ∑ y, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp
  have hshift : ∀ e : Site l, ∑ y, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) (y + e)‖ ^ 2 = 1 :=
    fun e => (Equiv.sum_comp (Equiv.addRight e)
      (fun y => ‖(Pi.single x (1 : ℂ) : Site l → ℂ) y‖ ^ 2)).trans hone
  have hsub : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    nlinarith [norm_sub_le a b, norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]
  have hE : gridEnergy (Pi.single x (1 : ℂ) : Site l → ℂ) ≤ 8 := by
    unfold gridEnergy
    refine (Finset.sum_le_sum fun y _ => add_le_add (hsub _ _) (hsub _ _)).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hshift, hone]
    norm_num
  unfold AndersonEdge.Annular.h1Sq
  rw [hone]
  nlinarith

/-- The native potential against one eighth of the form of `4 − A`, from (22.2) [eq:G28] on the
rectangles of scaled side at most `u^{−κ}` times a constant, and at single sites on a coarse mesh.
-/
private lemma pathForms_native : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ (l : ℕ) [NeZero l]
    (u h E κ : ℝ) (Z : Site l → ℝ), u₀ ≤ u → 3 ≤ κ → RestartScale l u h E →
    LocalGood h (u ^ κ) 0 (u ^ κ) Z →
      PotForm (2 * (C * (u ^ κ) ^ 2 * h ^ 2)) fun x => 2 * Z x := by
  obtain ⟨c, C, hc, hC, H⟩ := restart_potForm
  refine ⟨max (32 * C / c ^ 2) (576 / c), max 1 c, le_max_of_le_right (by positivity),
    le_max_left _ _, ?_⟩
  intro l _ u h E κ Z hu hκ hS hZ
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hcu : c ≤ u := (le_max_right _ _).trans hu
  obtain ⟨a, ha⟩ : ∃ a, a = u ^ κ := ⟨_, rfl⟩
  have hua : u ≤ a := by
    rw [ha]
    conv_lhs => rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hca : c ≤ a := hcu.trans hua
  have ha0 : 0 < a := hc.trans_le hca
  have hh := hS.mesh.1
  rw [← ha]
  by_cases hr : 8 * h ≤ c / (8 * a)
  · have hr8 : c / (8 * a) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1 := H l u h E (c / (8 * a)) (fun x => 2 * Z x) hS hr hr8 ?_
    · refine pathForms_potForm_mono ?_ h1
      have e : C * (c / (8 * a))⁻¹ ^ 2 * h ^ 2 = 2 * (32 * C / c ^ 2 * a ^ 2 * h ^ 2) := by
        field_simp
        ring
      rw [e]
      gcongr
      exact le_max_left _ _
    · intro x m₁ m₂ h1 h2 h3 h4 h5 f g
      have hb := hZ.box x m₁ m₂ h1 h2 h3 h4 f g
      rw [add_zero, ← ha] at hb
      have e : ∑ y ∈ AndersonEdge.Packet.latBox x m₁ m₂, star (f y) * ((2 * Z y : ℝ) : ℂ) * g y
          = 2 * ∑ y ∈ AndersonEdge.Packet.latBox x m₁ m₂, star (f y) * (Z y : ℂ) * g y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        push_cast
        ring
      rw [e, norm_mul, RCLike.norm_ofNat]
      refine (mul_le_mul_of_nonneg_left hb zero_le_two).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h6 : a * (h * max (m₁ : ℝ) m₂) ≤ a * (4 * (c / (8 * a))) :=
        mul_le_mul_of_nonneg_left h5 ha0.le
      have e2 : a * (4 * (c / (8 * a))) = c / 2 := by
        field_simp
        ring
      linarith
  · have hpt : ∀ x, |Z x| ≤ 576 / c * a ^ 2 * h ^ 2 := by
      intro x
      have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
      have hb := hZ.box x 1 1 le_rfl le_rfl hl hl (Pi.single x 1) (Pi.single x 1)
      have hbox : AndersonEdge.Packet.latBox x 1 1 = {x} := by
        simp [AndersonEdge.Packet.latBox]
      have hH0 : 0 ≤ AndersonEdge.Annular.h1Sq h (Pi.single x (1 : ℂ)) :=
        add_nonneg (by positivity) (by unfold gridEnergy; positivity)
      rw [hbox, Finset.sum_singleton, add_zero, ← ha, Real.mul_self_sqrt hH0] at hb
      simp only [Pi.single_eq_same, star_one, one_mul, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Nat.cast_one, max_self] at hb
      have h9 : |Z x| ≤ a * h * 9 :=
        hb.trans (mul_le_mul_of_nonneg_left (pathForms_h1_single hh.le hS.mesh.2 x)
          (by positivity))
      have hbig : c < 64 * a * h := by
        have h10 := not_le.1 hr
        rw [div_lt_iff₀ (by positivity)] at h10
        linarith
      have h11 : 1 ≤ 64 * a * h / c := by
        rw [one_le_div hc]
        exact hbig.le
      refine h9.trans ?_
      calc a * h * 9 ≤ a * h * 9 * (64 * a * h / c) :=
            le_mul_of_one_le_right (by positivity) h11
        _ = 576 / c * a ^ 2 * h ^ 2 := by ring
    refine restart_potForm_sup fun x => ?_
    have h12 : 576 / c * a ^ 2 * h ^ 2 ≤ max (32 * C / c ^ 2) (576 / c) * a ^ 2 * h ^ 2 := by
      gcongr
      exact le_max_right _ _
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((hpt x).trans h12) zero_le_two

/-- The rule of §35 [sec:compress] for the moved diagonal is homogeneous, (35.4) [eq:I4]. -/
private lemma pathForms_jump {l : ℕ} [NeZero l] {h Lc H₀ : ℝ} {d Pd : Site l → ℝ} (c : ℝ)
    (hJ : JumpRule h Lc H₀ d Pd) : JumpRule h Lc H₀ (fun x => c * d x) fun x => c * Pd x := by
  rcases hJ with ⟨h1, ι, J, corner, s₁, s₂, p, hC, rfl⟩ | ⟨h1, rfl⟩
  · refine Or.inl ⟨h1, ι, J, corner, s₁, s₂, p,
      ⟨hC.family, fun x hx => hC.cover x (right_ne_zero_of_mul hx), hC.anchor⟩, ?_⟩
    funext x
    unfold pointDiag
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · rw [mul_zero]
  · exact Or.inr ⟨h1, rfl⟩

/-- The moved diagonal against one eighth of the form of `4 − A`, (35.19) [eq:I20]. -/
private lemma pathForms_moved (κ : ℝ) (hκ : 0 ≤ κ) : ∃ κ' u₀ : ℝ, 0 < κ' ∧ 2 ≤ u₀ ∧
    ∀ u : ℝ, u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (h E : ℝ) (e Pe : Site l → ℝ),
      RestartScale l u h E → LocalDiag h (u ^ κ) e →
        JumpRule h (listCost u) (sizeCut u) e Pe →
          PotForm (2 * (u ^ κ' / 2 * h ^ 2)) fun x => 2 * -Pe x := by
  obtain ⟨κ', u₀, hκ', H⟩ := rule_potForm (κ + 2) (by linarith)
  refine ⟨κ', max 2 u₀, hκ', le_max_left _ _, fun u hu l _ h E e Pe hS hD hJ => ?_⟩
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hD2 : LocalDiag h (u ^ (κ + 2)) fun x => 2 * e x := by
    intro x m h1 h2 h3
    have h4 := hD x m h1 h2 h3
    have e4 : ∑ y ∈ AndersonEdge.Packet.latBox x m m, (2 * e y) ^ 2 =
        4 * ∑ y ∈ AndersonEdge.Packet.latBox x m m, e y ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have h5 : 4 ≤ u ^ 2 := by nlinarith
    rw [e4, Real.rpow_add hu0, Real.rpow_two]
    calc 4 * ∑ y ∈ AndersonEdge.Packet.latBox x m m, e y ^ 2 ≤ 4 * (u ^ κ * h ^ 2) := by linarith
      _ ≤ u ^ 2 * (u ^ κ * h ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = u ^ κ * u ^ 2 * h ^ 2 := by ring
  have h6 := H u ((le_max_right _ _).trans hu) l h E _ _ hS hD2 (pathForms_jump 2 hJ)
  have e7 : (fun x => 2 * -Pe x) = fun x => -(2 * Pe x) := by
    funext x
    ring
  rw [e7]
  exact pathForms_potForm_mono (le_of_eq (by ring)) h6

/-! ### The signed blocks -/

/-- The operator norm of a sum of matrices, each of norm at most `c`, is at most their number times
`c`. -/
private lemma pathForms_opNorm_sum {l : ℕ} [NeZero l] {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Site l) (Site l) ℂ) {c t : ℝ} (hc : 0 ≤ c) (hM : ∀ i, OpNormLe (M i) c)
    (ht : (Fintype.card ι : ℝ) * c ≤ t) : OpNormLe (∑ i, M i) t := by
  intro v
  have h1 : ∀ a, ‖((∑ i, M i) *ᵥ v) a‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, ‖(M i *ᵥ v) a‖ ^ 2 := by
    intro a
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  have h2 : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ a, ‖((∑ i, M i) *ᵥ v) a‖ ^ 2
      ≤ ∑ a, (Fintype.card ι : ℝ) * ∑ i, ‖(M i *ᵥ v) a‖ ^ 2 := Finset.sum_le_sum fun a _ => h1 a
    _ = (Fintype.card ι : ℝ) * ∑ i, ∑ a, ‖(M i *ᵥ v) a‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card ι : ℝ) * ∑ _i : ι, c ^ 2 * ∑ a, ‖v a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hM i v) (Nat.cast_nonneg _)
    _ = ((Fintype.card ι : ℝ) * c) ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ t ^ 2 * ∑ a, ‖v a‖ ^ 2 := by gcongr

/-- A sum of signed layers is a signed part of (42.2) [eq:L36] at `X = −2 log h`. -/
private lemma pathForms_layers {l : ℕ} [NeZero l] {h K K' X : ℝ} {nl : ℕ} {cg : Fin nl → CellGrid l}
    {Bl : Fin nl → Matrix (Site l) (Site l) ℂ} (hB : SignedLayers h K cg Bl) (hh : 0 < h)
    (hX : Real.exp (-X) = h ^ 2) (hX2 : Real.exp (X / 2) = h⁻¹) (hK : K ^ 2 ≤ K') :
    SignedPart (∑ j, Bl j) K' X := by
  have h1 : 1 ≤ K := hB.one_le
  have hK0 : 0 ≤ K := zero_le_one.trans h1
  have hKK : K ≤ K' := (le_self_pow₀ h1 two_ne_zero).trans hK
  refine ⟨?_, ?_, fun x z hxz => ?_⟩
  · exact Finset.sum_induction Bl RealSym (fun _ _ => transferSquares_rs_add)
      ⟨Matrix.isHermitian_zero, fun _ _ => by rw [Matrix.zero_apply, Complex.zero_im]⟩
      fun j _ => hB.real j
  · rw [hX]
    refine pathForms_opNorm_sum Bl (mul_nonneg hK0 (sq_nonneg h)) hB.norm ?_
    rw [Fintype.card_fin, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hK) (sq_nonneg h)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hB.layers hK0
  · rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra hne
    have h2 := hB.range j x z (by_contra fun hc => hne (hB.block j x z hc))
    have hd : AndersonEdge.torusDist x z = Anderson2D.torusDist x z := by
      simp only [AndersonEdge.torusDist, Anderson2D.torusDist, AndersonEdge.cyclicDist,
        Anderson2D.cyclicDist]
    rw [hd, mul_comm] at h2
    rw [hX2, ← div_eq_mul_inv, div_lt_iff₀ hh] at hxz
    exact (h2.trans hKK).not_gt hxz

/-- The negative of a signed part of (42.2) [eq:L36] is one. -/
private lemma pathForms_signed_neg {l : ℕ} [NeZero l] {B : Matrix (Site l) (Site l) ℂ} {K X : ℝ}
    (h : SignedPart B K X) : SignedPart (-B) K X := by
  refine ⟨⟨h.real.1.neg, fun x z => ?_⟩, fun v => ?_, fun x z hxz => ?_⟩
  · rw [Matrix.neg_apply, Complex.neg_im, h.real.2, neg_zero]
  · simp only [Matrix.neg_mulVec, Pi.neg_apply, norm_neg]
    exact h.norm_le v
  · rw [Matrix.neg_apply, h.range_le x z hxz, neg_zero]

/-- A signed part of (42.2) [eq:L36] stays one with a larger constant. -/
private lemma pathForms_signed_mono {l : ℕ} [NeZero l] {B : Matrix (Site l) (Site l) ℂ}
    {K K' X : ℝ} (hK : 0 ≤ K) (h : K ≤ K') (hB : SignedPart B K X) : SignedPart B K' X := by
  refine ⟨hB.real, fun v => (hB.norm_le v).trans ?_, fun x z hxz =>
    hB.range_le x z (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) hxz)⟩
  gcongr

/-- A block with columns of first norms at most `M` in sum of squares has the absolute sum of its
entries at most `M`, (42.1) [eq:L35]. -/
private lemma pathForms_entries {l N r : ℕ} [NeZero l] {M : ℝ} {F : Finset (Site l)}
    {R : Matrix (Site l) (Site l) ℂ} {W : Matrix (Site l) (Fin N) ℝ} {s : Fin N → ℝ}
    (h : BlockCols M F R W s r) : ∑ x, ∑ z, ‖R x z‖ ≤ M := by
  have h1 : ∀ x z, ‖R x z‖ ≤ ∑ i, |W x i| * |W z i| := by
    intro x z
    rw [h.eq]
    simp only [toC, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (h.coeff i)) (abs_nonneg _)
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => h1 x z).trans
    (le_trans (le_of_eq ?_) h.cols)
  rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_comm (f := fun z i => |W x i| * |W z i|), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [sq, Finset.sum_mul_sum]

/-! ### The changes -/

/-- The changes on the path are polynomial, (42.2) [eq:L36]. -/
theorem path_forms (κ : ℝ) (hκ : 0 < κ) : ∃ p : ℝ, PathForms κ p := by
  obtain ⟨C, u₁, hC, hu₁, HX⟩ := pathForms_native
  obtain ⟨κ', u₂, hκ', hu₂, HP⟩ := pathForms_moved κ hκ.le
  obtain ⟨p, hp⟩ : ∃ p, p = max (max (2 * max 3 κ) κ') (max (2 * κ) (κ + 1)) + 1 := ⟨_, rfl⟩
  have hp' : p - 1 = max (max (2 * max 3 κ) κ') (max (2 * κ) (κ + 1)) := by
    rw [hp, add_sub_cancel_right]
  have p1 : 2 * max 3 κ ≤ p - 1 := hp' ▸ le_max_of_le_left (le_max_left _ _)
  have p2 : κ' ≤ p - 1 := hp' ▸ le_max_of_le_left (le_max_right _ _)
  have p3 : 2 * κ ≤ p - 1 := hp' ▸ le_max_of_le_right (le_max_left _ _)
  have p4 : κ + 1 ≤ p - 1 := hp' ▸ le_max_of_le_right (le_max_right _ _)
  have p0 : 0 < p := by linarith only [p4, hκ]
  refine ⟨p, p0, max (max u₁ u₂) (C + 1), le_max_of_le_left (le_max_of_le_left hu₁), ?_⟩
  intro H K l kt n _ _ Ωs _ Q A₀ a ε N0 AF D 𝒞 hu hQ hS m h1 _ ω
  have huu₁ : u₁ ≤ H.u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huu₂ : u₂ ≤ H.u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have huC : C + 1 ≤ H.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ H.u := hu₁.trans huu₁
  have hu0 : 0 < H.u := zero_lt_one.trans_le hu1
  have hh := hS.mesh.1
  obtain ⟨X, hX⟩ : ∃ X, X = -(2 * Real.log H.h) := ⟨_, rfl⟩
  have hX1 : Real.exp (-X) = H.h ^ 2 := by
    rw [hX, neg_neg, two_mul, Real.exp_add, Real.exp_log hh, sq]
  have hX2 : Real.exp (X / 2) = H.h⁻¹ := by
    rw [hX, show -(2 * Real.log H.h) / 2 = -Real.log H.h by ring, Real.exp_neg, Real.exp_log hh]
  rw [← hX]
  -- the powers of `u`
  have hpow : ∀ q : ℝ, q ≤ p - 1 → H.u ^ q ≤ H.u ^ (p - 1) := fun q hq =>
    Real.rpow_le_rpow_of_exponent_le hu1 hq
  have hup : ∀ q : ℝ, q ≤ p → H.u ^ q ≤ H.u ^ p := fun q hq =>
    Real.rpow_le_rpow_of_exponent_le hu1 hq
  have hstep : H.u ^ p = H.u * H.u ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu0, Real.rpow_one]
  have hP1 : 0 ≤ H.u ^ (p - 1) := (Real.rpow_pos_of_pos hu0 _).le
  have hR := hQ.resid
  -- the moved diagonal and the signed blocks of a set of tiles
  have hPe : ∀ S : Finset (TileIndex kt kt), PotForm (2 * (H.u ^ κ' / 2 * H.h ^ 2))
      fun x => 2 * -(∑ a ∈ S, Q.Pe ω a x) := fun S =>
    HP H.u huu₂ l H.h (4 - H.d) _ _ hS (hR.localSq ω S) (hR.jump ω S)
  have hPe1 : ∀ S : Finset (TileIndex kt kt),
      PotForm (H.u ^ p * Real.exp (-X)) fun x => ∑ a ∈ S, Q.Pe ω a x := by
    intro S
    have h0 : PotForm (2 * 0) fun _ : Site l => (2 : ℝ) * 0 := restart_potForm_sup (by simp)
    have h3 := pathForms_neg (pathForms_add h0 (hPe S))
    simp only [zero_add, neg_neg] at h3
    refine pathForms_potForm_mono ?_ h3
    rw [hX1]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h4 := hup κ' (by linarith)
    linarith [Real.rpow_pos_of_pos hu0 κ']
  have hB : ∀ S : Finset (TileIndex kt kt), SignedPart (∑ a ∈ S, Q.Rs ω a) (H.u ^ p) X := by
    intro S
    obtain ⟨nl, cg, Bl, hL, hsum⟩ := hR.layers ω S
    rw [hsum]
    refine pathForms_layers hL hh hX1 hX2 ?_
    rw [← Real.rpow_natCast (H.u ^ κ), ← Real.rpow_mul hu0.le]
    exact hup _ (by push_cast; linarith)
  have hsplit : ∀ S : Finset (TileIndex kt kt), tilePt (Q.R 1 ω) S =
      diagonal (fun x => ((∑ a ∈ S, Q.Pe ω a x : ℝ) : ℂ)) + ∑ a ∈ S, Q.Rs ω a := by
    intro S
    ext x z
    rw [tilePt, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
    simp only [AsmPath.R, one_ne_zero, ite_false, Matrix.add_apply, Finset.sum_add_distrib,
      Matrix.diagonal_apply]
    rw [add_comm]
    split_ifs
    · rw [Complex.ofReal_sum]
    · rw [Finset.sum_const_zero]
  refine ⟨fun hω j hj hjn => ?_, ?_, fun S _ hcard _ => ?_⟩
  · have hL := hω j hj hjn
    have hXZ := HX l H.u H.h (4 - H.d) (max 3 κ) _ huu₁ (le_max_left _ _) hS hL
    refine ⟨fun x => (nodePt Q.g H.u Q.n₀ j ω).1 x + -(∑ a ∈ Q.left K H ω m, Q.Pe ω a x),
      -(∑ a ∈ Q.left K H ω m, Q.Rs ω a), ?_, ?_, pathForms_signed_neg (hB _)⟩
    · have hop : Q.op K H m ω = Anderson2D.hopping l - tilePt (Q.R 1 ω) (Q.left K H ω m) := by
        unfold AsmPath.op tileOp tilePt
        rw [min_eq_right h1]
      have hdiag : diagonal (fun x => (((nodePt Q.g H.u Q.n₀ j ω).1 x +
            -(∑ a ∈ Q.left K H ω m, Q.Pe ω a x) : ℝ) : ℂ)) =
          diagonal (fun x => (((nodePt Q.g H.u Q.n₀ j ω).1 x : ℝ) : ℂ)) -
            diagonal (fun x => ((∑ a ∈ Q.left K H ω m, Q.Pe ω a x : ℝ) : ℂ)) := by
        rw [diagonal_sub]
        refine congrArg diagonal (funext fun x => ?_)
        rw [Complex.ofReal_add, Complex.ofReal_neg, sub_eq_add_neg]
      rw [hdiag, respHam', hop, hsplit]
      abel
    · refine pathForms_potForm_mono ?_ (pathForms_add hXZ (hPe _))
      rw [hX1, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h3 : (H.u ^ max 3 κ) ^ 2 ≤ H.u ^ (p - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        exact hpow _ (by push_cast; linarith)
      have h4 := hpow κ' p2
      have h5 := mul_le_mul_of_nonneg_left h3 hC
      have h6 := mul_le_mul_of_nonneg_right huC hP1
      rw [hstep]
      linarith
  · exact ⟨_, _, hsplit _, hPe1 _, hB _⟩
  · refine ⟨fun x z hxz => ?_, _, _, hsplit S, hPe1 S, hB S, ?_⟩
    · rw [tilePt, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hsub : Q.Fa a ⊆ tileReg Q.Fa S := Finset.subset_biUnion_of_mem Q.Fa ha
      have h3 : Q.Rs ω a x z = 0 := by
        by_contra h
        have h4 := (hR.supp ω a).1 x z h
        exact hxz.elim (fun h5 => h5 (hsub h4.1)) fun h5 => h5 (hsub h4.2)
      rw [AsmPath.R, Matrix.add_apply, h3, zero_add, Matrix.diagonal_apply]
      simp only [one_ne_zero, ite_false]
      split_ifs with h
      · subst h
        have h4 : Q.Pe ω a x = 0 := by
          by_contra h6
          exact (or_self_iff.1 hxz) (hsub ((hR.supp ω a).2.1 x (Or.inr h6)))
        rw [h4, Complex.ofReal_zero]
      · rfl
    · have h3 : ∀ a ∈ S, ∑ x, ∑ z, ‖Q.Rs ω a x z‖ ≤ H.u ^ κ := by
        intro a _
        obtain ⟨N, W, s, r, -, hW⟩ := hR.factor a
        exact pathForms_entries (hW ω).1
      calc ∑ x, ∑ z, ‖(∑ a ∈ S, Q.Rs ω a) x z‖
          ≤ ∑ x, ∑ z, ∑ a ∈ S, ‖Q.Rs ω a x z‖ := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
            rw [Matrix.sum_apply]
            exact norm_sum_le _ _
        _ = ∑ a ∈ S, ∑ x, ∑ z, ‖Q.Rs ω a x z‖ := by
            rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
              Finset.sum_comm (f := fun z a => ‖Q.Rs ω a x z‖), Finset.sum_comm]
        _ ≤ ∑ _a ∈ S, H.u ^ κ := Finset.sum_le_sum h3
        _ = (S.card : ℝ) * H.u ^ κ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ H.u * H.u ^ κ := mul_le_mul_of_nonneg_right hcard (Real.rpow_pos_of_pos hu0 _).le
        _ = H.u ^ (κ + 1) := by rw [Real.rpow_add hu0, Real.rpow_one, mul_comm]
        _ ≤ H.u ^ p := hup _ (by linarith)

/-- A larger power of `u` bounds the changes too. -/
theorem PathForms.mono {κ p p' : ℝ} (hp : p ≤ p') (h : PathForms κ p) : PathForms κ p' := by
  obtain ⟨p0, u₀, hu₀, h⟩ := h
  refine ⟨p0.trans_le hp, u₀, hu₀, ?_⟩
  intro H K l kt n _ _ Ωs _ Q A₀ a ε N0 AF D 𝒞 hu hQ hS m h1 h2 ω
  have hu1 : 1 ≤ H.u := hu₀.trans hu
  have hK : H.u ^ p ≤ H.u ^ p' := Real.rpow_le_rpow_of_exponent_le hu1 hp
  have hK0 : 0 ≤ H.u ^ p := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu1) _).le
  have hform : ∀ {Δ : Matrix (Site l) (Site l) ℂ} {X : ℝ}, FormChange Δ (H.u ^ p) X →
      FormChange Δ (H.u ^ p') X := by
    rintro Δ X ⟨Z, B, e, hZ, hB⟩
    exact ⟨Z, B, e, pathForms_potForm_mono (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) hZ,
      pathForms_signed_mono hK0 hK hB⟩
  obtain ⟨g1, g2, g3⟩ := h H K l kt n Ωs Q A₀ a ε N0 AF D 𝒞 hu hQ hS m h1 h2 ω
  refine ⟨fun hω j hj hjn => hform (g1 hω j hj hjn), hform g2, fun S hS' hc hb => ?_⟩
  obtain ⟨hz, Z, B, e, hZ, hB, hsum⟩ := g3 S hS' hc hb
  exact ⟨hz, Z, B, e, pathForms_potForm_mono (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) hZ,
    pathForms_signed_mono hK0 hK hB, hsum.trans hK⟩

/-! ### The ranges and the native event -/

/-- Every scale of (31.3) [eq:R3] is at least `u^{0.00013}`. -/
private lemma pathForms_scale {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    u ^ (13 / 100000 : ℝ) ≤ levelScale u n := by
  have hD : 1 ≤ scaleD u := Real.one_le_rpow hu (by norm_num)
  have e : u ^ (13 / 100000 : ℝ) = scaleD u ^ (13 / 10 : ℝ) := by
    unfold scaleD
    rw [← Real.rpow_mul (zero_le_one.trans hu)]
    norm_num
  have hr : 0 ≤ ordRate := by norm_num [ordRate]
  have h1 : ∀ j : ℕ, 1 ≤ j → scaleD u ^ (13 / 10 : ℝ) ≤ ordScale u j := fun j hj => by
    have h2 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact Real.rpow_le_rpow_of_exponent_le hD
      (le_add_of_nonneg_right (mul_nonneg hr (by linarith)))
  rw [e]
  unfold levelScale
  split_ifs
  · exact h1 n hn
  · unfold lateScale
    refine (h1 numOrd (by unfold numOrd; omega)).trans
      (le_mul_of_one_le_right ?_ (Real.one_le_rpow hD (by positivity)))
    exact Real.rpow_nonneg (zero_le_one.trans hD) _

/-- **The ranges of the times and of the energy at a level**: the scales of a restart, the energy
near the edge, the shift and the volume against the time `t` of the level, the width in elapsed
time, and `t ≥ 60 log u`, the fields of a return that read the host and the grid only. -/
theorem path_ranges (J κ : ℝ) (hJ : 1 ≤ J) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (H : HostPar) (K : StageConst)
    (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (Q : AsmPath l kt n Ωs) (cs η A₀ a ε N0 AF D : ℝ) (𝒞 : SiteFam), u₀ ≤ H.u → 1 ≤ H.T →
    H.T ≤ H.u → 0 < cs → η ≤ 1 → HostParams cs J η H.u H.T H.M H.d l →
    Q.Ok K H A₀ κ 𝒞 a ε N0 AF D →
      RestartScale l H.u H.h (4 - H.d) ∧ 0 ≤ H.d ∧ H.d ≤ H.h ^ 2 ∧
      ∀ m, 1 ≤ m → m ≤ lastLevel → let t := Q.t H (m + 1)
        60 * Real.log H.u ≤ t ∧ 1 ≤ t ∧ 0 ≤ -(2 * Real.log H.h) ∧
        -(2 * Real.log H.h) ≤ Real.exp (t / 2) ∧ Real.log ((l : ℝ) ^ 2) ≤ Real.exp (t / 2) ∧
        remVar (1 / H.u) (gridTime Q.g (Q.nd (m + 1))) =
          Real.exp (-(t + -(2 * Real.log H.h))) / H.u := by
  have _ := hJ
  have h := (isLittleO_log_rpow_atTop (r := (13 / 100000 : ℝ)) (by norm_num)).bound
    (c := 1 / 60) (by norm_num)
  obtain ⟨u₁, h₁⟩ := Filter.eventually_atTop.1 h
  refine ⟨max u₁ 2, le_trans one_le_two (le_max_right _ _), ?_⟩
  intro H K l kt n _ _ Ωs _ Q cs η A₀ a ε N0 AF D 𝒞 hu _ hTu _ _ hH hQ
  have hu2 : 2 ≤ H.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ H.u := one_le_two.trans hu2
  have hu0 : 0 < H.u := zero_lt_one.trans_le hu1
  obtain ⟨Ng, x, hg⟩ := hQ.grid
  have hS := hg.scale.base
  have hh := hS.mesh
  have hlog : Real.log H.h ≤ 0 := Real.log_nonpos hh.1.le hh.2
  have hinv : 1 + -Real.log H.h ≤ 8 * H.u := by
    have := hS.log_le
    rwa [one_div, Real.log_inv] at this
  -- the volume
  have hl : Real.log l ≤ 14 * H.u := by
    have l0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
    have l1 := Real.log_le_log (mul_pos hh.1 l0) hg.scale.side.2
    rw [Real.log_exp, Real.log_mul hh.1.ne' l0.ne'] at l1
    linarith
  refine ⟨hS, hH.gap_nonneg, by linarith [hS.energy.1], fun m h1 h2 => ?_⟩
  intro t
  have ht : t = Q.τ m := hQ.times.2.2.2 m h1 h2
  have hlow : H.u ^ (13 / 100000 : ℝ) ≤ t :=
    ht ▸ (pathForms_scale hu1 h1).trans (hQ.times.2.2.1 m).1
  have ht60 : 60 * Real.log H.u ≤ t := by
    have h3 := h₁ H.u ((le_max_left _ _).trans hu)
    rw [Real.norm_of_nonneg (Real.log_nonneg hu1),
      Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at h3
    linarith
  have hexp : H.u ^ 30 ≤ Real.exp (t / 2) := by
    have h3 : H.u ^ 30 = Real.exp ((30 : ℕ) * Real.log H.u) := by
      rw [Real.exp_natCast_mul, Real.exp_log hu0]
    rw [h3]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have h30 : 28 * H.u ≤ H.u ^ 30 := by
    have h3 : (28 : ℝ) ≤ H.u ^ 29 :=
      le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hu2 29)
    rw [pow_succ H.u 29]
    exact mul_le_mul_of_nonneg_right h3 hu0.le
  refine ⟨ht60, (Real.one_le_rpow hu1 (by norm_num)).trans hlow, by linarith, by linarith, ?_, ?_⟩
  · rw [Real.log_pow]
    push_cast
    linarith
  · have e : t = gridTime Q.g (Q.nd (m + 1)) + 2 * Real.log H.h := by
      simp only [t, AsmPath.t, physTime]
    rw [e, show -(gridTime Q.g (Q.nd (m + 1)) + 2 * Real.log H.h + -(2 * Real.log H.h)) =
      -gridTime Q.g (Q.nd (m + 1)) by ring]
    unfold remVar
    rw [one_div_mul_eq_div]

/-- The event of the native potential on the path, (22.2) [eq:G28] and (22.3) [eq:G29] at all nodes
from the physical time zero on: it fails with probability at most `e^{−Du}`, for every power `D`. -/
theorem path_native (κ D : ℝ) (hκ : 3 ≤ κ) (hD : 0 < D) : ∃ u₀ : ℝ, ∀ (H : HostPar)
    (K : StageConst) (l kt n : ℕ) [NeZero l] [NeZero kt] (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (Q : AsmPath l kt n Ωs) (A₀ κ' a ε N0 AF D' : ℝ)
    (𝒞 : SiteFam), u₀ ≤ H.u → RestartScale l H.u H.h (4 - H.d) → Real.log l ≤ 14 * H.u →
    Q.Ok K H A₀ κ' 𝒞 a ε N0 AF D' →
      gridMeasure Q.P (natEvent Q.g (1 / H.u) H.h κ H.u Q.n₀ : Set (GridSpace (Site l) n Ωs))ᶜ ≤
        ENNReal.ofReal (Real.exp (-(D * H.u))) := by
  obtain ⟨u₀, h⟩ := natEvent_prob κ D hκ hD
  refine ⟨u₀, ?_⟩
  intro H K l kt n _ _ Ωs _ Q A₀ κ' a ε N0 AF D' 𝒞 hu hS hl hQ
  obtain ⟨Ng, x, hg⟩ := hQ.grid
  have hX : gridTime Q.g Q.n₀ = -(2 * Real.log H.h) := by
    have := hg.start.2
    unfold physTime at this
    linarith
  exact h l H.u H.h (4 - H.d) hu hS hl n Q.g Q.n₀ Ωs Q.P hg.start.1 hX

end AndersonEdge
