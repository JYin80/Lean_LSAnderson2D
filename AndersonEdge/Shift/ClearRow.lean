module

public import AndersonEdge.Shift.TwoTori

/-!
# A column of the inverse on two tori

The deterministic part of §63.3 [ss:localize:3]: the pencils on two tori agree on a square about the
source, or on an annulus of it, and the entries of the first inverse are small at some distance.
Then the columns at the source are close, respectively the far part of the second column is small.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Sampling

section

variable {n N : ℕ} [NeZero n] [NeZero N]

/-- `J_B g` of §63.3 [ss:localize:3]: a function on the torus of side `n`, moved to the torus of
side `N` on the square of radius `K` about the source and zero elsewhere. -/
def ballExt (K : ℕ) (o : Site n) (o' : Site N) (g : Site n → ℂ) (y : Site N) : ℂ :=
  if torusDist y o' ≤ K then g (nearMap N n o' o y) else 0

/-! ### One row of the pencil and the four steps -/

/-- One row of the pencil: the four steps and the diagonal. -/
private theorem clearRow_row {m : ℕ} [NeZero m] (v a : Site m → ℝ) (E : ℝ) (g : Site m → ℂ)
    (x : Site m) :
    (scatArg (torusHam m v) a E 0 *ᵥ g) x =
      g (x + (1, 0)) + g (x + -(1, 0)) + g (x + (0, 1)) + g (x + -(0, 1)) +
        (((v x - E : ℝ) : ℂ) - Complex.I * (a x : ℂ)) * g x := by
  have hh : (torusHam m v).map (fun r => (r : ℂ)) =
      Anderson2D.hopping m + Matrix.diagonal fun x => ((v x : ℝ) : ℂ) := by
    ext y z
    simp only [torusHam, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply]
    have h1 : (((Anderson2D.hopping m y z).re : ℝ) : ℂ) = Anderson2D.hopping m y z := by
      simp only [Anderson2D.hopping, Matrix.of_apply]
      split_ifs <;> simp
    split_ifs <;> simp [h1]
  have h2 : (Anderson2D.hopping m *ᵥ g) x =
      g (x + (1, 0)) + g (x - (1, 0)) + g (x + (0, 1)) + g (x - (0, 1)) := by
    simp only [Matrix.mulVec, dotProduct, Anderson2D.hopping, Matrix.of_apply, add_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold scatArg
  rw [hh]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, h2,
    ← sub_eq_add_neg]
  push_cast
  ring

/-- The torus distance is symmetric. -/
private theorem clearRow_comm {m : ℕ} [NeZero m] (x y : Site m) :
    torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm, min_comm (x.2 - y.2).val]

/-- The triangle inequality of the torus distance. -/
private theorem clearRow_tri {m : ℕ} [NeZero m] (x y z : Site m) :
    torusDist x z ≤ torusDist x y + torusDist y z :=
  Anderson2D.Return.transferSquares_torusDist_triangle x y z

/-- A site is at distance zero from itself. -/
private theorem clearRow_self {m : ℕ} [NeZero m] (x : Site m) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- After one step the distance to a site changes by at most one. -/
private theorem clearRow_adj {m : ℕ} [NeZero m] {s : Site m}
    (hs : s = (1, 0) ∨ s = -(1, 0) ∨ s = (0, 1) ∨ s = -(0, 1)) (y o : Site m) :
    torusDist (y + s) o ≤ torusDist y o + 1 ∧ torusDist y o ≤ torusDist (y + s) o + 1 := by
  have h1 : (1 : ZMod m).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hc : ∀ u t : ZMod m, t = 0 ∨ t = 1 ∨ t = -1 → cyclicDist u (u + t) ≤ 1 := by
    intro u t ht
    unfold cyclicDist
    rcases ht with rfl | rfl | rfl
    · simp
    · refine (min_le_right _ _).trans ?_
      rwa [add_sub_cancel_left]
    · refine (min_le_left _ _).trans ?_
      rwa [show u - (u + -1) = 1 by ring]
  have hys : torusDist y (y + s) ≤ 1 := by
    rcases hs with rfl | rfl | rfl | rfl <;>
      simp only [torusDist, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero] <;>
      exact max_le (hc _ _ (by simp)) (hc _ _ (by simp))
  refine ⟨?_, ?_⟩
  · have h := clearRow_tri (y + s) y o
    rw [clearRow_comm (y + s) y] at h
    omega
  · have h := clearRow_tri y (y + s) o
    omega

/-! ### The map of the squares -/

/-- The map to the first torus commutes with a step that starts or ends in the square. -/
private theorem clearRow_pull (o : Site n) (o' : Site N) {K : ℕ} (hN : 2 * (K + 1) < N)
    {y e : Site N} {e' : Site n}
    (he : (e, e') ∈ ({((1, 0), (1, 0)), (-(1, 0), -(1, 0)), ((0, 1), (0, 1)),
      (-(0, 1), -(0, 1))} : Set (Site N × Site n)))
    (he₂ : (-e, -e') ∈ ({((1, 0), (1, 0)), (-(1, 0), -(1, 0)), ((0, 1), (0, 1)),
      (-(0, 1), -(0, 1))} : Set (Site N × Site n)))
    (h : torusDist y o' ≤ K ∨ torusDist (y + e) o' ≤ K) :
    nearMap N n o' o (y + e) = nearMap N n o' o y + e' := by
  rcases h with h | h
  · exact nearMap_step o' o hN h he
  · have h1 := nearMap_step o' o hN h he₂
    rw [add_neg_cancel_right] at h1
    rw [h1, neg_add_cancel_right]

/-- The map of the squares is injective on a set in a square that fits in both tori. -/
private theorem clearRow_inj (o : Site n) (o' : Site N) {K : ℕ} (hn : 2 * K < n) (hN : 2 * K < N)
    {S : Finset (Site n)} (hS : ∀ x ∈ S, torusDist x o ≤ K) :
    Set.InjOn (nearMap n N o o') S := by
  intro x hx y hy h
  rw [← (nearMap_inv o o' hn hN (hS x hx)).2, ← (nearMap_inv o o' hn hN (hS y hy)).2, h]

/-- The extension of the source vector of the first torus is that of the second. -/
private theorem clearRow_source (o : Site n) (o' : Site N) {K : ℕ} (hn : 2 * K < n)
    (hN : 2 * K < N) : ballExt K o o' (Pi.single o 1) = Pi.single o' 1 := by
  have h0 : nearMap n N o o' o = o' := by simp [nearMap]
  have h1 : nearMap N n o' o o' = o := by
    have h := (nearMap_inv o o' hn hN (x := o) (by rw [clearRow_self]; omega)).2
    rwa [h0] at h
  funext y
  unfold ballExt
  by_cases hy : torusDist y o' ≤ K
  · have hiff : nearMap N n o' o y = o ↔ y = o' :=
      ⟨fun h => by rw [← (nearMap_inv o' o hN hn hy).2, h, h0], fun h => by rw [h, h1]⟩
    simp only [ite_eq_left hy, Pi.single_apply, hiff]
  · rw [ite_eq_right hy, Pi.single_eq_of_ne]
    rintro rfl
    exact hy (by rw [clearRow_self]; omega)

/-! ### Sums over sites -/

/-- A sum of a nonnegative function over an injective image is at most its total sum. -/
private theorem clearRow_image {α β : Type*} [Fintype β] {S : Finset α}
    {p : α → β} (hp : Set.InjOn p S) {F : β → ℝ} (hF : ∀ z, 0 ≤ F z) :
    ∑ y ∈ S, F (p y) ≤ ∑ z, F z := by
  classical
  rw [← Finset.sum_image hp]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hF z

/-- A function supported on a set, bounded there through the four neighbours of an injective image
of the site, has square sum at most `16` times the sum of the bound. -/
private theorem clearRow_layer {l m : ℕ} [NeZero l] [NeZero m] {S : Finset (Site m)}
    {p : Site m → Site l} (hp : Set.InjOn p S) (e : Site m → ℂ) {h : Site l → ℝ}
    (h0 : ∀ z, 0 ≤ h z) (hz : ∀ y ∉ S, e y = 0)
    (hb : ∀ y ∈ S, ‖e y‖ ^ 2 ≤
      4 * (h (p y + (1, 0)) + h (p y + -(1, 0)) + h (p y + (0, 1)) + h (p y + -(0, 1)))) :
    ∑ y, ‖e y‖ ^ 2 ≤ 16 * ∑ z, h z := by
  have hs : ∀ s : Site l, ∑ y ∈ S, h (p y + s) ≤ ∑ z, h z := fun s =>
    (clearRow_image hp (F := fun z => h (z + s)) fun _ => h0 _).trans_eq
      (Equiv.sum_comp (Equiv.addRight s) h)
  rw [← Finset.sum_subset (Finset.subset_univ S) fun y _ hy => by simp [hz y hy]]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [hs (1, 0), hs (-(1, 0)), hs (0, 1), hs (-(0, 1))]

/-- The square of a sum of four terms. -/
private theorem clearRow_four {a b c d : ℂ} {α β γ δ : ℝ} (ha : ‖a‖ ^ 2 ≤ α) (hb : ‖b‖ ^ 2 ≤ β)
    (hc : ‖c‖ ^ 2 ≤ γ) (hd : ‖d‖ ^ 2 ≤ δ) : ‖a + b + c + d‖ ^ 2 ≤ 4 * (α + β + γ + δ) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add₄_le (a := a) (b := b) (c := c) (d := d)) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- The operator norm on square sums. -/
private theorem clearRow_l2 {m : ℕ} [NeZero m] (M : Matrix (Site m) (Site m) ℂ)
    (e : Site m → ℂ) : ∑ y, ‖(M *ᵥ e) y‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ y, ‖e y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 e)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

/-! ### The error of the extension -/

/-- The error `A J - J A₀` at a site where the diagonals agree if the site is in the square: only
the bonds that leave or enter the square remain. -/
private theorem clearRow_err {K : ℕ} (hN : 2 * (K + 1) < N) (v₀ a₀ : Site n → ℝ)
    (v a : Site N → ℝ) (E : ℝ) (o : Site n) (o' : Site N) (g : Site n → ℂ) (y : Site N)
    (hd : torusDist y o' ≤ K → v y = v₀ (nearMap N n o' o y) ∧ a y = a₀ (nearMap N n o' o y)) :
    (scatArg (torusHam N v) a E 0 *ᵥ ballExt K o o' g) y -
        ballExt K o o' (scatArg (torusHam n v₀) a₀ E 0 *ᵥ g) y =
      ((if torusDist (y + (1, 0)) o' ≤ K then (1 : ℂ) else 0) -
            (if torusDist y o' ≤ K then 1 else 0)) * g (nearMap N n o' o y + (1, 0)) +
        ((if torusDist (y + -(1, 0)) o' ≤ K then (1 : ℂ) else 0) -
            (if torusDist y o' ≤ K then 1 else 0)) * g (nearMap N n o' o y + -(1, 0)) +
        ((if torusDist (y + (0, 1)) o' ≤ K then (1 : ℂ) else 0) -
            (if torusDist y o' ≤ K then 1 else 0)) * g (nearMap N n o' o y + (0, 1)) +
        ((if torusDist (y + -(0, 1)) o' ≤ K then (1 : ℂ) else 0) -
            (if torusDist y o' ≤ K then 1 else 0)) * g (nearMap N n o' o y + -(0, 1)) := by
  have key : ∀ (e : Site N) (e' : Site n),
      (e, e') ∈ ({((1, 0), (1, 0)), (-(1, 0), -(1, 0)), ((0, 1), (0, 1)),
        (-(0, 1), -(0, 1))} : Set (Site N × Site n)) →
      (-e, -e') ∈ ({((1, 0), (1, 0)), (-(1, 0), -(1, 0)), ((0, 1), (0, 1)),
        (-(0, 1), -(0, 1))} : Set (Site N × Site n)) →
      ballExt K o o' g (y + e) =
        (if torusDist (y + e) o' ≤ K then 1 else 0) * g (nearMap N n o' o y + e') := by
    intro e e' he he₂
    unfold ballExt
    split_ifs with h
    · rw [clearRow_pull o o' hN he he₂ (Or.inr h), one_mul]
    · rw [zero_mul]
  have h0 : ∀ f : Site n → ℂ, ballExt K o o' f y =
      (if torusDist y o' ≤ K then 1 else 0) * f (nearMap N n o' o y) := fun f => by
    unfold ballExt
    split_ifs <;> simp
  rw [clearRow_row, h0 g, h0 (scatArg (torusHam n v₀) a₀ E 0 *ᵥ g), clearRow_row,
    key (1, 0) (1, 0) (by simp) (by simp), key (-(1, 0)) (-(1, 0)) (by simp) (by simp),
    key (0, 1) (0, 1) (by simp) (by simp), key (-(0, 1)) (-(0, 1)) (by simp) (by simp)]
  by_cases hK : torusDist y o' ≤ K
  · rw [ite_eq_left hK, (hd hK).1, (hd hK).2]
    ring
  · rw [ite_eq_right hK]
    ring

/-- One bond that leaves or enters the square reads the function on the two layers. -/
private theorem clearRow_term {K : ℕ} (hn : 2 * (K + 1) < n) (hN : 2 * (K + 1) < N) (o : Site n)
    (o' : Site N) (g : Site n → ℂ) {y e : Site N} {e' : Site n}
    (he : (e, e') ∈ ({((1, 0), (1, 0)), (-(1, 0), -(1, 0)), ((0, 1), (0, 1)),
      (-(0, 1), -(0, 1))} : Set (Site N × Site n)))
    (he₂ : (-e, -e') ∈ ({((1, 0), (1, 0)), (-(1, 0), -(1, 0)), ((0, 1), (0, 1)),
      (-(0, 1), -(0, 1))} : Set (Site N × Site n)))
    (hl : K ≤ torusDist y o') (hu : torusDist y o' ≤ K + 1) :
    ‖((if torusDist (y + e) o' ≤ K then (1 : ℂ) else 0) -
          (if torusDist y o' ≤ K then 1 else 0)) * g (nearMap N n o' o y + e')‖ ^ 2 ≤
      if K ≤ torusDist (nearMap N n o' o y + e') o ∧
          torusDist (nearMap N n o' o y + e') o ≤ K + 1 then
        ‖g (nearMap N n o' o y + e')‖ ^ 2 else 0 := by
  have hs : e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at he
    exact he.imp And.left (Or.imp And.left (Or.imp And.left And.left))
  have hadj := clearRow_adj hs y o'
  have hdist : torusDist y o' ≤ K ∨ torusDist (y + e) o' ≤ K → torusDist (y + e) o' ≤ K + 1 →
      torusDist (nearMap N n o' o y + e') o = torusDist (y + e) o' := fun h h' => by
    rw [← clearRow_pull o o' hN he he₂ h]
    exact (nearMap_inv o' o hN hn h').1
  by_cases h1 : torusDist (y + e) o' ≤ K <;> by_cases h2 : torusDist y o' ≤ K
  · rw [ite_eq_left h1, ite_eq_left h2, sub_self, zero_mul, norm_zero, zero_pow two_ne_zero]
    split_ifs <;> positivity
  · have h3 := hdist (Or.inr h1) (by omega)
    rw [ite_eq_left h1, ite_eq_right h2, sub_zero, one_mul, ite_eq_left (by omega)]
  · have h3 := hdist (Or.inl h2) (by omega)
    rw [ite_eq_right h1, ite_eq_left h2, zero_sub, neg_one_mul, norm_neg, ite_eq_left (by omega)]
  · rw [ite_eq_right h1, ite_eq_right h2, sub_self, zero_mul, norm_zero, zero_pow two_ne_zero]
    split_ifs <;> positivity

variable {v₀ a₀ : Site n → ℝ} {v a : Site N → ℝ} {E : ℝ} {o : Site n} {o' : Site N} {K : ℕ}

/-- The error `(A J - J A₀) g` of §63.3 [ss:localize:3]: it vanishes at every site that is not in
the two layers at `K` and at which the coefficients agree, and when the coefficients agree on the
whole square its norm is at most eight times that of `g` on the two layers. -/
theorem ballExt_arg (hn : 2 * (K + 1) < n) (hN : 2 * (K + 1) < N) (g : Site n → ℂ) :
    let A₀ := scatArg (torusHam n v₀) a₀ E 0
    let A := scatArg (torusHam N v) a E 0
    let e : Site N → ℂ := A *ᵥ ballExt K o o' g - ballExt K o o' (A₀ *ᵥ g)
    (∀ x, torusDist x o < K → v (nearMap n N o o' x) = v₀ x → a (nearMap n N o o' x) = a₀ x →
      e (nearMap n N o o' x) = 0) ∧ (∀ y, K + 1 < torusDist y o' → e y = 0) ∧
    ((∀ x, torusDist x o ≤ K → v (nearMap n N o o' x) = v₀ x ∧ a (nearMap n N o o' x) = a₀ x) →
      ∑ y, ‖e y‖ ^ 2 ≤ 64 * ∑ x, if K ≤ torusDist x o ∧ torusDist x o ≤ K + 1 then ‖g x‖ ^ 2
        else 0) := by
  intro A₀ A e
  have c1 : ∀ x, torusDist x o < K → v (nearMap n N o o' x) = v₀ x →
      a (nearMap n N o o' x) = a₀ x → e (nearMap n N o o' x) = 0 := by
    intro x hx hv ha
    obtain ⟨h1, h2⟩ := nearMap_inv o o' (K := K) (by omega) (by omega) hx.le
    have hy : ∀ s : Site N, s = (1, 0) ∨ s = -(1, 0) ∨ s = (0, 1) ∨ s = -(0, 1) →
        torusDist (nearMap n N o o' x + s) o' ≤ K := fun s hs => by
      have := (clearRow_adj hs (nearMap n N o o' x) o').1
      omega
    refine (clearRow_err hN v₀ a₀ v a E o o' g _ fun _ => ?_).trans ?_
    · rw [h2]
      exact ⟨hv, ha⟩
    rw [ite_eq_left (hy (1, 0) (by simp)), ite_eq_left (hy (-(1, 0)) (by simp)),
      ite_eq_left (hy (0, 1) (by simp)), ite_eq_left (hy (-(0, 1)) (by simp)),
      ite_eq_left (show torusDist (nearMap n N o o' x) o' ≤ K by omega)]
    ring
  have c2 : ∀ y, K + 1 < torusDist y o' → e y = 0 := by
    intro y hy
    have hy' : ∀ s : Site N, s = (1, 0) ∨ s = -(1, 0) ∨ s = (0, 1) ∨ s = -(0, 1) →
        ¬torusDist (y + s) o' ≤ K := fun s hs => by
      have := (clearRow_adj hs y o').2
      omega
    refine (clearRow_err hN v₀ a₀ v a E o o' g y fun h => absurd h (by omega)).trans ?_
    rw [ite_eq_right (hy' (1, 0) (by simp)), ite_eq_right (hy' (-(1, 0)) (by simp)),
      ite_eq_right (hy' (0, 1) (by simp)), ite_eq_right (hy' (-(0, 1)) (by simp)),
      ite_eq_right (show ¬torusDist y o' ≤ K by omega)]
    ring
  refine ⟨c1, c2, fun hv => ?_⟩
  have hψ : ∀ y, torusDist y o' ≤ K + 1 → torusDist (nearMap N n o' o y) o = torusDist y o' ∧
      nearMap n N o o' (nearMap N n o' o y) = y := fun y hy => nearMap_inv o' o hN hn hy
  set h : Site n → ℝ := fun z =>
    if K ≤ torusDist z o ∧ torusDist z o ≤ K + 1 then ‖g z‖ ^ 2 else 0 with hh
  have h0 : ∀ z, 0 ≤ h z := fun z => by
    simp only [hh]
    split_ifs <;> positivity
  have hlay : ∑ y, ‖e y‖ ^ 2 ≤ 16 * ∑ z, h z := by
    refine clearRow_layer
      (S := Finset.univ.filter fun y => K ≤ torusDist y o' ∧ torusDist y o' ≤ K + 1)
      (p := nearMap N n o' o)
      (clearRow_inj o' o hN hn fun y hy => (Finset.mem_filter.1 hy).2.2) e h0 ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_cases hlt : torusDist y o' < K
      · obtain ⟨h1, h2⟩ := hψ y (by omega)
        have hx := hv (nearMap N n o' o y) (by omega)
        have h3 := c1 (nearMap N n o' o y) (by omega) hx.1 hx.2
        rwa [h2] at h3
      · exact c2 y (by omega)
    · intro y hy
      obtain ⟨hl, hu⟩ := (Finset.mem_filter.1 hy).2
      have hd : torusDist y o' ≤ K →
          v y = v₀ (nearMap N n o' o y) ∧ a y = a₀ (nearMap N n o' o y) := fun hK => by
        obtain ⟨h1, h2⟩ := hψ y (by omega)
        have hx := hv (nearMap N n o' o y) (by omega)
        rwa [h2] at hx
      have he : e y = _ := clearRow_err hN v₀ a₀ v a E o o' g y hd
      rw [he]
      exact clearRow_four (clearRow_term hn hN o o' g (by simp) (by simp) hl hu)
        (clearRow_term hn hN o o' g (by simp) (by simp) hl hu)
        (clearRow_term hn hN o o' g (by simp) (by simp) hl hu)
        (clearRow_term hn hN o o' g (by simp) (by simp) hl hu)
  have : 0 ≤ ∑ z, h z := Finset.sum_nonneg fun z _ => h0 z
  linarith

/-- The columns at the source when all coefficients agree within `K`, §63.3 [ss:localize:3]: `ε`
bounds the entries of the first inverse from `K` on, by (63.4) [disp:localize:4]. -/
theorem agree_column (hn : 2 * (K + 1) < n) (hN : 2 * (K + 1) < N)
    (hu₀ : IsUnit (scatArg (torusHam n v₀) a₀ E 0).det)
    (hu : IsUnit (scatArg (torusHam N v) a E 0).det) {ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∀ x, torusDist x o ≤ K → v (nearMap n N o o' x) = v₀ x ∧ a (nearMap n N o o' x) = a₀ x)
    (hf : ∀ x, K ≤ torusDist x o → ‖scatResolvent (torusHam n v₀) a₀ E 0 x o‖ ≤ ε) :
    ∑ y, ‖scatResolvent (torusHam N v) a E 0 y o' -
        ballExt K o o' (fun x => scatResolvent (torusHam n v₀) a₀ E 0 x o) y‖ ^ 2 ≤
      (8 * ‖scatResolvent (torusHam N v) a E 0‖ * n * ε) ^ 2 := by
  have herr := (ballExt_arg (v₀ := v₀) (a₀ := a₀) (v := v) (a := a) (E := E) (o := o) (o' := o')
    (K := K) hn hN (fun x => scatResolvent (torusHam n v₀) a₀ E 0 x o)).2.2 hv
  set G := scatResolvent (torusHam N v) a E 0
  set G₀ := scatResolvent (torusHam n v₀) a₀ E 0
  set g : Site n → ℂ := fun x => G₀ x o with hg
  have h2 : G * scatArg (torusHam N v) a E 0 = 1 := Matrix.nonsing_inv_mul _ hu
  have h3 : scatArg (torusHam n v₀) a₀ E 0 * G₀ = 1 := Matrix.mul_nonsing_inv _ hu₀
  have hg' : g = G₀ *ᵥ Pi.single o 1 := by
    ext x
    simp [hg]
  have hAg : scatArg (torusHam n v₀) a₀ E 0 *ᵥ g = Pi.single o 1 := by
    rw [hg', Matrix.mulVec_mulVec, h3, Matrix.one_mulVec]
  rw [hAg, clearRow_source o o' (K := K) (by omega) (by omega)] at herr
  set e := scatArg (torusHam N v) a E 0 *ᵥ ballExt K o o' g - Pi.single o' 1 with he
  have hGe : G *ᵥ e = ballExt K o o' g - G *ᵥ Pi.single o' 1 := by
    rw [he, Matrix.mulVec_sub, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hsum : ∑ y, ‖G y o' - ballExt K o o' g y‖ ^ 2 = ∑ y, ‖(G *ᵥ e) y‖ ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hGe, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, norm_sub_rev]
  have hcount : ∑ x, (if K ≤ torusDist x o ∧ torusDist x o ≤ K + 1 then ‖g x‖ ^ 2 else 0) ≤
      (n : ℝ) ^ 2 * ε ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (ε ^ 2) fun x _ => ?_).trans_eq ?_
    · split_ifs with h
      · exact pow_le_pow_left₀ (norm_nonneg _) (hf x h.1) 2
      · positivity
    · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, sq (n : ℝ)]
  rw [hsum]
  refine (clearRow_l2 G e).trans ?_
  refine (mul_le_mul_of_nonneg_left (herr.trans (mul_le_mul_of_nonneg_left hcount
    (by norm_num))) (sq_nonneg ‖G‖)).trans_eq ?_
  ring

/-- The far part of the column at the source behind a clean annulus, §63.3 [ss:localize:3]: the
coefficients agree at the distances between `K₁ - w` and `K₁ + w` from the source, and `ε` bounds
the entries of the first inverse from the distance `w` on. Nothing is asked of the coefficients
elsewhere. -/
theorem clean_column (hn : 2 * (K + 1) < n) (hN : 2 * (K + 1) < N)
    (hu₀ : IsUnit (scatArg (torusHam n v₀) a₀ E 0).det)
    (hu : IsUnit (scatArg (torusHam N v) a E 0).det) {ε : ℝ} (hε : 0 ≤ ε) {K₁ w : ℕ} (hw : 1 ≤ w)
    (hw₁ : w ≤ K₁) (hK : K₁ + w < K)
    (hv : ∀ x, K₁ ≤ torusDist x o + w → torusDist x o ≤ K₁ + w →
      v (nearMap n N o o' x) = v₀ x ∧ a (nearMap n N o o' x) = a₀ x)
    (hf : ∀ x y, w ≤ torusDist x y → ‖scatResolvent (torusHam n v₀) a₀ E 0 x y‖ ≤ ε) :
    ∑ y, (if K₁ < torusDist y o' then ‖scatResolvent (torusHam N v) a E 0 y o'‖ ^ 2 else 0) ≤
      (8 * ‖scatResolvent (torusHam N v) a E 0‖ ^ 2 * ‖scatArg (torusHam n v₀) a₀ E 0‖ *
        (n : ℝ) ^ 2 * ε) ^ 2 := by
  set G := scatResolvent (torusHam N v) a E 0
  set G₀ := scatResolvent (torusHam n v₀) a₀ E 0
  have h1 : scatArg (torusHam N v) a E 0 * G = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : G * scatArg (torusHam N v) a E 0 = 1 := Matrix.nonsing_inv_mul _ hu
  have h3 : G₀ * scatArg (torusHam n v₀) a₀ E 0 = 1 := Matrix.nonsing_inv_mul _ hu₀
  set u : Site N → ℂ := fun y => G y o' with hudef
  have hu' : u = G *ᵥ Pi.single o' 1 := by
    ext y
    simp [hudef]
  have hAu : scatArg (torusHam N v) a E 0 *ᵥ u = Pi.single o' 1 := by
    rw [hu', Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  -- the column beyond the middle of the annulus, and the commutator applied to the column
  set θ : Site N → ℂ := fun y => if K₁ < torusDist y o' then 1 else 0 with hθ
  set t : Site N → ℂ := fun y => θ y * u y with ht
  set c := scatArg (torusHam N v) a E 0 *ᵥ t with hcdef
  have hGc : G *ᵥ c = t := by
    rw [hcdef, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  have hc : ∀ y, c y = (θ (y + (1, 0)) - θ y) * u (y + (1, 0)) +
      (θ (y + -(1, 0)) - θ y) * u (y + -(1, 0)) + (θ (y + (0, 1)) - θ y) * u (y + (0, 1)) +
      (θ (y + -(0, 1)) - θ y) * u (y + -(0, 1)) := by
    intro y
    have hsrc : θ y * (scatArg (torusHam N v) a E 0 *ᵥ u) y = 0 := by
      rw [hAu]
      by_cases h : y = o'
      · simp [hθ, h, clearRow_self]
      · rw [Pi.single_eq_of_ne h, mul_zero]
    rw [clearRow_row] at hsrc
    rw [hcdef, clearRow_row]
    simp only [ht]
    linear_combination hsrc
  set S : Finset (Site N) :=
    Finset.univ.filter fun y => K₁ ≤ torusDist y o' ∧ torusDist y o' ≤ K₁ + 1 with hS
  set h' : Site N → ℝ := fun z =>
    if K₁ ≤ torusDist z o' ∧ torusDist z o' ≤ K₁ + 1 then ‖u z‖ ^ 2 else 0 with hh'
  have h'0 : ∀ z, 0 ≤ h' z := fun z => by
    simp only [hh']
    split_ifs <;> positivity
  have hcb : ∑ y, ‖c y‖ ^ 2 ≤ 16 * ∑ z, h' z := by
    refine clearRow_layer (S := S) (p := id) Function.injective_id.injOn c h'0 ?_ ?_
    · intro y hy
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have key : ∀ s : Site N, s = (1, 0) ∨ s = -(1, 0) ∨ s = (0, 1) ∨ s = -(0, 1) →
          θ (y + s) = θ y := fun s hs => by
        have hadj := clearRow_adj hs y o'
        have hiff : K₁ < torusDist (y + s) o' ↔ K₁ < torusDist y o' := by omega
        simp only [hθ, hiff]
      rw [hc, key (1, 0) (by simp), key (-(1, 0)) (by simp), key (0, 1) (by simp),
        key (-(0, 1)) (by simp)]
      ring
    · intro y _
      have key : ∀ s : Site N, s = (1, 0) ∨ s = -(1, 0) ∨ s = (0, 1) ∨ s = -(0, 1) →
          ‖(θ (y + s) - θ y) * u (y + s)‖ ^ 2 ≤ h' (y + s) := fun s hs => by
        have hadj := clearRow_adj hs y o'
        by_cases ha : K₁ < torusDist (y + s) o' <;> by_cases hb : K₁ < torusDist y o'
        · simp only [hθ, ite_eq_left ha, ite_eq_left hb, sub_self, zero_mul, norm_zero]
          simpa using h'0 (y + s)
        · have : K₁ ≤ torusDist (y + s) o' ∧ torusDist (y + s) o' ≤ K₁ + 1 := by omega
          simp only [hθ, hh', ite_eq_left ha, ite_eq_right hb, ite_eq_left this, sub_zero, one_mul,
            le_refl]
        · have : K₁ ≤ torusDist (y + s) o' ∧ torusDist (y + s) o' ≤ K₁ + 1 := by omega
          simp only [hθ, hh', ite_eq_right ha, ite_eq_left hb, ite_eq_left this, zero_sub,
            neg_one_mul, norm_neg, le_refl]
        · simp only [hθ, ite_eq_right ha, ite_eq_right hb, sub_self, zero_mul, norm_zero]
          simpa using h'0 (y + s)
      rw [hc]
      exact clearRow_four (key (1, 0) (by simp)) (key (-(1, 0)) (by simp))
        (key (0, 1) (by simp)) (key (-(0, 1)) (by simp))
  -- the column on the square, read in the first torus
  set U : Site n → ℂ := ballExt K o' o u with hU
  set f := scatArg (torusHam n v₀) a₀ E 0 *ᵥ U with hfdef
  have hGf : G₀ *ᵥ f = U := by
    rw [hfdef, Matrix.mulVec_mulVec, h3, Matrix.one_mulVec]
  have hfsupp : ∀ x, K₁ ≤ torusDist x o + w → torusDist x o ≤ K₁ + w → x ≠ o → f x = 0 := by
    intro x hx1 hx2 hxo
    have hinv := (nearMap_inv o o' (K := K) (x := x) (by omega) (by omega) (by omega)).2
    have hstep : ∀ (e : Site n) (e' : Site N),
        (e, e') ∈ ({((1, 0), (1, 0)), (-(1, 0), -(1, 0)), ((0, 1), (0, 1)),
          (-(0, 1), -(0, 1))} : Set (Site n × Site N)) →
        e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1) →
        U (x + e) = u (nearMap n N o o' x + e') := by
      intro e e' he hs
      have hadj := clearRow_adj hs x o
      rw [hU]
      unfold ballExt
      rw [ite_eq_left (by omega), nearMap_step o o' hn (show torusDist x o ≤ K by omega) he]
    have hUx : U x = u (nearMap n N o o' x) := by
      rw [hU]
      unfold ballExt
      rw [ite_eq_left (show torusDist x o ≤ K by omega)]
    have hrow : (scatArg (torusHam N v) a E 0 *ᵥ u) (nearMap n N o o' x) = 0 := by
      rw [hAu, Pi.single_eq_of_ne]
      intro h
      have h4 := (nearMap_inv o o' (K := 0) (x := o) (by omega) (by omega)
        (by rw [clearRow_self])).2
      have h5 : nearMap n N o o' o = o' := by simp [nearMap]
      rw [h] at hinv
      rw [h5] at h4
      exact hxo (hinv.symm.trans h4)
    rw [clearRow_row] at hrow
    obtain ⟨hv1, ha1⟩ := hv x hx1 hx2
    rw [hfdef, clearRow_row, hstep (1, 0) (1, 0) (by simp) (by simp),
      hstep (-(1, 0)) (-(1, 0)) (by simp) (by simp), hstep (0, 1) (0, 1) (by simp) (by simp),
      hstep (-(0, 1)) (-(0, 1)) (by simp) (by simp), hUx, ← hv1, ← ha1]
    exact hrow
  have hfar : ∀ x, K₁ ≤ torusDist x o → torusDist x o ≤ K₁ + 1 → ‖U x‖ ≤ ε * ∑ x', ‖f x'‖ := by
    intro x hx1 hx2
    rw [← congrFun hGf x, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ => ?_)
    by_cases hz : f x' = 0
    · simp [hz]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (hf x x' ?_) (norm_nonneg _)
    have hx' : x' = o ∨ torusDist x' o + w < K₁ ∨ K₁ + w < torusDist x' o := by
      by_contra hcon
      rw [not_or, not_or] at hcon
      exact hz (hfsupp x' (by omega) (by omega) hcon.1)
    rcases hx' with rfl | h | h
    · omega
    · have := clearRow_tri x x' o
      omega
    · have := clearRow_tri x' x o
      rw [clearRow_comm x' x] at this
      omega
  have hsumh : ∑ z, h' z ≤ (n : ℝ) ^ 4 * ε ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
    set F : Site n → ℝ := fun x =>
      if K₁ ≤ torusDist x o ∧ torusDist x o ≤ K₁ + 1 then ‖U x‖ ^ 2 else 0 with hF
    have hF0 : ∀ x, 0 ≤ F x := fun x => by
      simp only [hF]
      split_ifs <;> positivity
    have hmem : ∀ z ∈ S, K₁ ≤ torusDist z o' ∧ torusDist z o' ≤ K₁ + 1 := fun z hz =>
      (Finset.mem_filter.1 hz).2
    have heq : ∑ z, h' z = ∑ z ∈ S, F (nearMap N n o' o z) := by
      rw [← Finset.sum_subset (Finset.subset_univ S) fun z _ hz => by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [hh', ite_eq_right hz]]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := hmem z hz
      obtain ⟨hd, hinv⟩ := nearMap_inv o' o (K := K) (x := z) (by omega) (by omega) (by omega)
      have hUz : U (nearMap N n o' o z) = u z := by
        rw [hU]
        unfold ballExt
        rw [ite_eq_left (by omega), hinv]
      simp only [hh', hF, hd, hUz]
    have hinj : Set.InjOn (nearMap N n o' o) S :=
      clearRow_inj o' o (K := K) (by omega) (by omega) fun z hz => by
        have := hmem z hz
        omega
    have hcard : (Finset.univ : Finset (Site n)).card = n ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
    have hbound : ∀ x, F x ≤ (ε * ∑ x', ‖f x'‖) ^ 2 := fun x => by
      simp only [hF]
      split_ifs with h
      · exact pow_le_pow_left₀ (norm_nonneg _) (hfar x h.1 h.2) 2
      · positivity
    have hcs : (∑ x', ‖f x'‖) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => ‖f x‖)).trans_eq ?_
      rw [hcard, Nat.cast_pow]
    calc ∑ z, h' z = ∑ z ∈ S, F (nearMap N n o' o z) := heq
      _ ≤ ∑ x, F x := clearRow_image hinj hF0
      _ ≤ (n : ℝ) ^ 2 * (ε * ∑ x', ‖f x'‖) ^ 2 := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => hbound x).trans_eq ?_
        rw [hcard, nsmul_eq_mul, Nat.cast_pow]
      _ = (n : ℝ) ^ 2 * ε ^ 2 * (∑ x', ‖f x'‖) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 * ε ^ 2 * ((n : ℝ) ^ 2 * ∑ x, ‖f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (n : ℝ) ^ 4 * ε ^ 2 * ∑ x, ‖f x‖ ^ 2 := by ring
  have hu2 : ∑ y, ‖u y‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    have h1 : ∑ y, ‖(Pi.single o' 1 : Site N → ℂ) y‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single o' (fun y _ hy => by simp [hy]) (by simp)]
      simp
    have h := clearRow_l2 G (Pi.single o' 1)
    rwa [← hu', h1, mul_one] at h
  have hU2 : ∑ x, ‖U x‖ ^ 2 ≤ ∑ y, ‖u y‖ ^ 2 := by
    set B : Finset (Site n) := Finset.univ.filter fun x => torusDist x o ≤ K with hB
    have hinj : Set.InjOn (nearMap n N o o') B :=
      clearRow_inj o o' (K := K) (by omega) (by omega) fun x hx => (Finset.mem_filter.1 hx).2
    rw [← Finset.sum_subset (Finset.subset_univ B) fun x _ hx => by
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hU, ballExt, hx]]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x hx => ?_)
      (clearRow_image hinj (F := fun y => ‖u y‖ ^ 2) fun y => by positivity)
    have hx' := (Finset.mem_filter.1 hx).2
    simp only [hU, ballExt, ite_eq_left hx']
  have hf2 : ∑ x, ‖f x‖ ^ 2 ≤ ‖scatArg (torusHam n v₀) a₀ E 0‖ ^ 2 * ‖G‖ ^ 2 :=
    (clearRow_l2 _ U).trans (mul_le_mul_of_nonneg_left (hU2.trans hu2) (sq_nonneg _))
  have hlhs : ∑ y, (if K₁ < torusDist y o' then ‖G y o'‖ ^ 2 else 0) =
      ∑ y, ‖(G *ᵥ c) y‖ ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hGc]
    simp only [ht, hθ, hudef]
    split_ifs <;> simp
  rw [hlhs]
  calc ∑ y, ‖(G *ᵥ c) y‖ ^ 2 ≤ ‖G‖ ^ 2 * ∑ y, ‖c y‖ ^ 2 := clearRow_l2 G c
    _ ≤ ‖G‖ ^ 2 * (16 * ((n : ℝ) ^ 4 * ε ^ 2 *
          (‖scatArg (torusHam n v₀) a₀ E 0‖ ^ 2 * ‖G‖ ^ 2))) := by
      refine mul_le_mul_of_nonneg_left (hcb.trans ?_) (sq_nonneg _)
      refine mul_le_mul_of_nonneg_left (hsumh.trans ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left hf2 (by positivity)
    _ = 16 * (‖G‖ ^ 2 * ‖scatArg (torusHam n v₀) a₀ E 0‖ * (n : ℝ) ^ 2 * ε) ^ 2 := by ring
    _ ≤ 64 * (‖G‖ ^ 2 * ‖scatArg (torusHam n v₀) a₀ E 0‖ * (n : ℝ) ^ 2 * ε) ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = (8 * ‖G‖ ^ 2 * ‖scatArg (torusHam n v₀) a₀ E 0‖ * (n : ℝ) ^ 2 * ε) ^ 2 := by ring

end

end AndersonEdge
