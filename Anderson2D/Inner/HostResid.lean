module

public import Anderson2D.Assign.Moment
public import Anderson2D.Host.Cover
public import Anderson2D.Inner.HostRun

/-!
# The residuals and the costs of a warm evolution

The residual blocks with their prices, the moments of the costs, the budget event, the window cost
of a path and the sources on the reference state, for §33 and §34.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.PathWarm Anderson2D.Stage
open Anderson2D.Assign Anderson2D.Trans
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Anderson2D.Inner

/-! ### Tiles and supertiles on one axis -/

section Axis

variable {L k q : ℕ}

/-- `n` tiles on an axis have together between `n⌊L/k⌋` and `n(⌊L/k⌋ + 1)` sites. -/
private theorem resid_start_step (hk : 1 ≤ k) (j : ℤ) (n : ℕ) :
    (n : ℤ) * Host.tileLen L k ≤ Host.tileStart L k (j + n) - Host.tileStart L k j ∧
      Host.tileStart L k (j + n) - Host.tileStart L k j ≤ (n : ℤ) * (Host.tileLen L k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (Host.tileStart_step (L := L) hk (j + n)).1
    have e : j + ((n + 1 : ℕ) : ℤ) = j + n + 1 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) * Host.tileLen L k = n * Host.tileLen L k + Host.tileLen L k := by
      push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℤ) * (Host.tileLen L k + 1) =
        n * (Host.tileLen L k + 1) + (Host.tileLen L k + 1) := by
      push_cast; ring
    rw [e, e1, e2]
    omega

/-- The starts of the tiles are monotone. -/
private theorem resid_start_mono (hk : 1 ≤ k) {i j : ℤ} (h : i ≤ j) :
    Host.tileStart L k i ≤ Host.tileStart L k j := by
  have h1 := (resid_start_step (L := L) hk i (j - i).toNat).1
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h1
  have h2 : (0 : ℤ) ≤ (j - i) * Host.tileLen L k := mul_nonneg (by omega) (by positivity)
  omega

/-- The tile of a site from any integer representative of the site. -/
private theorem resid_tile_rep [NeZero L] (hk : 1 ≤ k) (W : ℤ) : ∃ j : ℤ,
    ((Host.tileOf L k (W : ZMod L) : ℕ) : ZMod k) = (j : ZMod k) ∧
      Host.tileStart L k j ≤ W ∧ W < Host.tileStart L k (j + 1) := by
  obtain ⟨-, h1, h2⟩ := Host.tileOf_spec (L := L) hk (W : ZMod L)
  have hk0 : (k : ℤ) ≠ 0 := by omega
  have hper : ∀ j : ℤ, Host.tileStart L k (j + W / L * k) = Host.tileStart L k j + W / L * L := by
    intro j
    unfold Host.tileStart
    rw [show (j + W / L * k) * (L : ℤ) = j * L + W / L * L * k by ring,
      Int.add_mul_ediv_right _ _ hk0]
  have hW : ((W : ZMod L).val : ℤ) + W / L * L = W := by
    rw [ZMod.val_intCast, mul_comm]; exact Int.emod_add_mul_ediv W L
  refine ⟨(Host.tileOf L k (W : ZMod L) : ℤ) + W / L * k, by push_cast; simp, ?_, ?_⟩
  · rw [hper]; omega
  · rw [show (Host.tileOf L k (W : ZMod L) : ℤ) + W / L * k + 1 =
      (Host.tileOf L k (W : ZMod L) : ℤ) + 1 + W / L * k by ring, hper]
    omega

/-- The supertile of a site from any integer representative of the site. -/
private theorem resid_super_rep [NeZero L] [NeZero k] (hk : 1 ≤ k) (hq : 1 ≤ q) (W : ℤ) : ∃ J : ℤ,
    ((Host.tileOf k q ((Host.tileOf L k (W : ZMod L) : ℕ) : ZMod k) : ℕ) : ZMod q) =
      (J : ZMod q) ∧ Host.tileStart L k (Host.tileStart k q J) ≤ W ∧
      W < Host.tileStart L k (Host.tileStart k q (J + 1)) := by
  obtain ⟨j, h1, h2, h3⟩ := resid_tile_rep (L := L) hk W
  obtain ⟨J, h4, h5, h6⟩ := resid_tile_rep (L := k) hq j
  exact ⟨J, by rw [h1, h4], (resid_start_mono hk h5).trans h2,
    h3.trans_le (resid_start_mono hk (by omega))⟩

/-- `n` supertiles on an axis: the number of their sites. -/
private theorem resid_super_step (hk : 1 ≤ k) (hq : 1 ≤ q) (J : ℤ) (n : ℕ) :
    (n : ℤ) * (Host.tileLen k q * Host.tileLen L k) ≤
        Host.tileStart L k (Host.tileStart k q (J + n)) -
          Host.tileStart L k (Host.tileStart k q J) ∧
      Host.tileStart L k (Host.tileStart k q (J + n)) -
          Host.tileStart L k (Host.tileStart k q J) ≤
        (n : ℤ) * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) := by
  obtain ⟨h1, h2⟩ := resid_start_step (L := k) hq J n
  have h0 : (0 : ℤ) ≤ n * Host.tileLen k q := by positivity
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (h0.trans h1)
  obtain ⟨h3, h4⟩ := resid_start_step (L := L) hk (Host.tileStart k q J) r
  rw [show Host.tileStart k q J + (r : ℤ) = Host.tileStart k q (J + n) by omega] at h3 h4
  rw [hr] at h1 h2
  have h5 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ Host.tileLen L k by positivity)
  have h6 := mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ Host.tileLen L k + 1 by positivity)
  constructor <;> linarith

/-- A cyclic distance is realized by a shift. -/
private theorem resid_shift {l : ℕ} [NeZero l] (x y : ZMod l) :
    ∃ δ : ℤ, (δ.natAbs = cyclicDist x y) ∧ y = x + δ :=
  ⟨(y - x).valMinAbs, by rw [combesThomas_cyc_comm, combesThomas_cyc_eq], by
    rw [ZMod.coe_valMinAbs]; ring⟩

/-- The distance of two sites on an axis against the distance of their supertiles. -/
private theorem resid_axis [NeZero L] [NeZero k] [NeZero q] (hk : 1 ≤ k) (hq : 1 ≤ q)
    (x z : ZMod L) :
    let σ : ZMod L → ZMod q := fun t =>
      ((Host.tileOf k q ((Host.tileOf L k t : ℕ) : ZMod k) : ℕ) : ZMod q)
    ((cyclicDist (σ x) (σ z) : ℤ) - 1) * (Host.tileLen k q * Host.tileLen L k) ≤
        cyclicDist x z ∧
      (cyclicDist x z : ℤ) ≤ ((cyclicDist (σ x) (σ z) : ℤ) + 1) *
        ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) := by
  intro σ
  have hx : (((x.val : ℤ)) : ZMod L) = x := by push_cast; exact ZMod.natCast_zmod_val x
  obtain ⟨I, a1, a2, a3⟩ := resid_super_rep (L := L) hk hq (x.val : ℤ)
  rw [hx] at a1
  constructor
  · obtain ⟨δ, hδ, hz⟩ := resid_shift x z
    obtain ⟨J, b1, b2, b3⟩ := resid_super_rep (L := L) hk hq ((x.val : ℤ) + δ)
    have hz' : (((x.val : ℤ) + δ : ℤ) : ZMod L) = z := by rw [Int.cast_add, hx, hz]
    rw [hz'] at b1
    have hd : cyclicDist (σ x) (σ z) ≤ (J - I).natAbs := by
      have h := combesThomas_cyc_le (σ x) (J - I)
      have e : σ x + ((J - I : ℤ) : ZMod q) = σ z := by
        change _ = _ at a1; change _ = _ at b1
        simp only [σ, a1, b1]; push_cast; ring
      rwa [e] at h
    rw [← hδ]
    have hlo : (0 : ℤ) ≤ Host.tileLen k q * Host.tileLen L k := by positivity
    have key : ((J - I).natAbs - 1 : ℤ) * (Host.tileLen k q * Host.tileLen L k) ≤ δ.natAbs := by
      rcases lt_trichotomy I J with h | h | h
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ J - (I + 1) by omega)
        have h1 := (resid_super_step (L := L) hk hq (I + 1) n).1
        rw [show I + 1 + (n : ℤ) = J by omega] at h1
        rw [show ((J - I).natAbs - 1 : ℤ) = n by omega]
        omega
      · subst h
        simp only [sub_self, Int.natAbs_zero]
        have : (0 : ℤ) ≤ δ.natAbs := by positivity
        push_cast at this ⊢
        linarith
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ I - (J + 1) by omega)
        have h1 := (resid_super_step (L := L) hk hq (J + 1) n).1
        rw [show J + 1 + (n : ℤ) = I by omega] at h1
        rw [show ((J - I).natAbs - 1 : ℤ) = n by omega]
        omega
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hlo) key
    omega
  · obtain ⟨m, hm, hz⟩ := resid_shift (σ x) (σ z)
    have hz' : (((z.val : ℤ)) : ZMod L) = z := by push_cast; exact ZMod.natCast_zmod_val z
    obtain ⟨J, b1, b2, b3⟩ := resid_super_rep (L := L) hk hq (z.val : ℤ)
    rw [hz'] at b1
    obtain ⟨c, hc⟩ : ∃ c : ℤ, J = I + m + q * c := by
      have h1 : ((J : ℤ) : ZMod q) = ((I + m : ℤ) : ZMod q) := by
        rw [← b1, Int.cast_add, ← a1]; exact hz
      have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
      obtain ⟨c, hc⟩ := h2
      exact ⟨c, by omega⟩
    have hq0 : (q : ℤ) ≠ 0 := by omega
    have hk0 : (k : ℤ) ≠ 0 := by omega
    have hper : ∀ i : ℤ, Host.tileStart L k (Host.tileStart k q (i + q * c)) =
        Host.tileStart L k (Host.tileStart k q i) + L * c := fun i => by
      have h1 : Host.tileStart k q (i + q * c) = Host.tileStart k q i + k * c := by
        unfold Host.tileStart
        rw [show (i + q * c) * (k : ℤ) = i * k + k * c * q by ring, Int.add_mul_ediv_right _ _ hq0]
      rw [h1]
      unfold Host.tileStart
      rw [show ∀ u : ℤ, (u + k * c) * (L : ℤ) = u * L + L * c * k from fun u => by ring,
        Int.add_mul_ediv_right _ _ hk0]
    rw [hc, hper] at b2
    rw [hc, show I + m + q * c + 1 = I + m + 1 + q * c by ring, hper] at b3
    have hd : cyclicDist x z ≤ ((z.val : ℤ) - L * c - x.val).natAbs := by
      have h := combesThomas_cyc_le x ((z.val : ℤ) - L * c - x.val)
      have e : x + (((z.val : ℤ) - L * c - x.val : ℤ) : ZMod L) = z := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]
        ring
      rwa [e] at h
    rw [← hm]
    rcases le_total 0 m with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      have h1 := (resid_super_step (L := L) hk hq I (n + 1)).2
      have h2 := (resid_super_step (L := L) hk hq I n).1
      have h3 := resid_super_step (L := L) hk hq I 1
      push_cast at h1 h3
      rw [← add_assoc] at h1
      have h4 : (0 : ℤ) ≤ n * (Host.tileLen k q * Host.tileLen L k) := by positivity
      have h5 : (0 : ℤ) ≤ n * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) := by positivity
      have h6 : ((n : ℤ).natAbs + 1 : ℤ) * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) =
        n * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) +
          1 * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) := by
        rw [Int.natAbs_natCast]; ring
      rw [h6]
      have h7 : ((n : ℤ) + 1) * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) =
        n * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) +
          1 * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) := by ring
      rw [h7] at h1
      omega
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
      obtain rfl : m = -(n : ℤ) := by omega
      have h1 := (resid_super_step (L := L) hk hq (I + -(n : ℤ)) (n + 1)).2
      have h2 := (resid_super_step (L := L) hk hq (I + -(n : ℤ)) n).1
      have h3 := resid_super_step (L := L) hk hq (I + -(n : ℤ)) 1
      rw [show I + -(n : ℤ) + (n : ℤ) = I by ring] at h2
      push_cast at h1 h3
      rw [show I + -(n : ℤ) + ((n : ℤ) + 1) = I + 1 by ring] at h1
      have h4 : (0 : ℤ) ≤ n * (Host.tileLen k q * Host.tileLen L k) := by positivity
      have h5 : (0 : ℤ) ≤ n * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) := by positivity
      have h6 : ((-(n : ℤ)).natAbs + 1 : ℤ) * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) =
        n * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) +
          1 * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]; ring
      rw [h6]
      have h7 : ((n : ℤ) + 1) * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) =
        n * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) +
          1 * ((Host.tileLen k q + 1) * (Host.tileLen L k + 1)) := by ring
      rw [h7] at h1
      omega

/-- The supertile of a tile that meets the window of `a` is at distance at most one from the
supertile of a site within a quarter tile of `a`, on one axis. -/
private theorem resid_window [NeZero L] [NeZero k] [NeZero q] (hk : 4 ≤ k) (hq : 1 ≤ q)
    (h2 : 2 ≤ Host.tileLen k q) {a b : ℕ} {x y w : ZMod L}
    (hy : Host.tileOf L k y = a) (hxy : cyclicDist x y ≤ Host.tileLen L k / 4)
    (hw : Host.tileOf L k w = b)
    (hwin : (w - (Host.tileStart L k ((a : ℤ) - 1) : ZMod L)).val < Host.winLen L k a) :
    cyclicDist ((Host.tileOf k q ((Host.tileOf L k x : ℕ) : ZMod k) : ℕ) : ZMod q)
      ((Host.tileOf k q ((b : ℕ) : ZMod k) : ℕ) : ZMod q) ≤ 1 := by
  have hk1 : 1 ≤ k := by omega
  have hrep := fun W : ℤ => resid_tile_rep (L := L) hk1 W
  have hmono := fun {i j : ℤ} (h : i ≤ j) => resid_start_mono (L := L) hk1 h
  -- the tile of `x` is within one step of `a`
  obtain ⟨e, he, hea⟩ : ∃ e : ℤ, ((Host.tileOf L k x : ℕ) : ZMod k) = ((a + e : ℤ) : ZMod k) ∧
      e.natAbs ≤ 1 := by
    obtain ⟨δ, hδ, hxδ⟩ := resid_shift y x
    rw [combesThomas_cyc_comm] at hδ
    obtain ⟨-, c1, c2⟩ := Host.tileOf_spec (L := L) hk1 y
    rw [hy] at c1 c2
    obtain ⟨j, d1, d2, d3⟩ := hrep ((y.val : ℤ) + δ)
    have e1 : (((y.val : ℤ) + δ : ℤ) : ZMod L) = x := by
      push_cast; rw [ZMod.natCast_zmod_val, hxδ]
    rw [e1] at d1
    have hlo := (resid_start_step (L := L) hk1 ((a : ℤ) + 1) 1).1
    have hlo' := (resid_start_step (L := L) hk1 ((a : ℤ) - 1) 1).1
    push_cast at hlo hlo'
    rw [sub_add_cancel] at hlo'
    refine ⟨j - a, by rw [d1]; push_cast; ring, ?_⟩
    by_contra hcon
    rcases le_total (a : ℤ) j with h | h
    · have := hmono (show (a : ℤ) + 1 + 1 ≤ j by omega)
      omega
    · have := hmono (show j + 1 ≤ (a : ℤ) - 1 by omega)
      omega
  -- the tile `b` is within one step of `a`
  obtain ⟨f, hf, hfa⟩ : ∃ f : ℤ, ((b : ℕ) : ZMod k) = ((a + f : ℤ) : ZMod k) ∧ f.natAbs ≤ 1 := by
    set r := (w - (Host.tileStart L k ((a : ℤ) - 1) : ZMod L)).val with hr
    obtain ⟨j, d1, d2, d3⟩ := hrep (Host.tileStart L k ((a : ℤ) - 1) + r)
    have e1 : ((Host.tileStart L k ((a : ℤ) - 1) + r : ℤ) : ZMod L) = w := by
      push_cast; rw [hr, ZMod.natCast_zmod_val]; ring
    rw [e1, hw] at d1
    have h3 := hmono (show (a : ℤ) - 1 ≤ a + 2 by omega)
    unfold Host.winLen at hwin
    refine ⟨j - a, by rw [d1]; push_cast; ring, ?_⟩
    by_contra hcon
    rcases le_total (a : ℤ) j with h | h
    · have := hmono (show (a : ℤ) + 2 ≤ j by omega)
      omega
    · have := hmono (show j + 1 ≤ (a : ℤ) - 1 by omega)
      omega
  -- the supertiles
  set c : ZMod k := ((Host.tileOf L k x : ℕ) : ZMod k) with hc
  have hbc : ((b : ℕ) : ZMod k) = c + ((f - e : ℤ) : ZMod k) := by
    rw [hf, he]; push_cast; ring
  obtain ⟨-, c1, c2⟩ := Host.tileOf_spec (L := k) hq c
  obtain ⟨j, d1, d2, d3⟩ := resid_tile_rep (L := k) hq ((c.val : ℤ) + (f - e))
  have e1 : (((c.val : ℤ) + (f - e) : ℤ) : ZMod k) = ((b : ℕ) : ZMod k) := by
    rw [hbc, Int.cast_add]; congr 1; push_cast; exact ZMod.natCast_zmod_val c
  rw [e1] at d1
  set i := Host.tileOf k q c with hi
  have hlo := (resid_start_step (L := k) hq ((i : ℤ) + 1) 1).1
  have hlo' := (resid_start_step (L := k) hq ((i : ℤ) - 1) 1).1
  push_cast at hlo hlo'
  rw [sub_add_cancel] at hlo'
  have h4 := combesThomas_cyc_le ((i : ℕ) : ZMod q) (j - i)
  rw [show ((i : ℕ) : ZMod q) + ((j - i : ℤ) : ZMod q) = (j : ZMod q) by push_cast; ring,
    ← d1] at h4
  refine h4.trans ?_
  by_contra hcon
  rcases le_total (i : ℤ) j with h | h
  · have := resid_start_mono (L := k) hq (show (i : ℤ) + 1 + 1 ≤ j by omega)
    omega
  · have := resid_start_mono (L := k) hq (show j + 1 ≤ (i : ℤ) - 1 by omega)
    omega

end Axis

/-! ### Support and ranks of the residuals of the cells -/

section Cell

/-- A function with `f(0) = 0` of a real matrix has no entry in a column where the matrix has
none. -/
private theorem resid_cfc_supp {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {s : ι → Prop} (hs : ∀ x z, ¬ s z → A x z = 0) {f : ℝ → ℝ} (hf : f 0 = 0) (x z : ι)
    (hz : ¬ s z) : cfc f A x z = 0 := by
  by_cases hA : IsSelfAdjoint A
  · have hfin : (spectrum ℝ A ∪ {0}).Finite :=
      (Matrix.finite_real_spectrum (A := A)).union (Set.finite_singleton 0)
    obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t ∈ spectrum ℝ A ∪ {0}, p.eval t = f t :=
      ⟨Lagrange.interpolate hfin.toFinset id f, fun t ht =>
        Lagrange.eval_interpolate_at_node (s := hfin.toFinset) (v := id) f
          (Set.injOn_id _) (hfin.mem_toFinset.2 ht)⟩
    have e : cfc f A = Polynomial.aeval A p := by
      rw [← cfc_polynomial p A hA]
      exact cfc_congr fun t ht => (hp t (Or.inl ht)).symm
    have h0 : p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hp 0 (Or.inr rfl), hf]
    rw [e, Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Matrix.smul_apply]
    cases m with
    | zero => rw [h0, zero_smul]
    | succ m =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_zero fun u _ => by rw [hs u z hz, mul_zero],
        smul_zero]
  · rw [cfc_apply_of_not_predicate A hA, Matrix.zero_apply]

/-- A function of a real matrix is symmetric. -/
private theorem resid_cfc_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (A : Matrix ι ι ℝ) (x z : ι) : cfc f A x z = cfc f A z x := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  have h1 := congrFun (congrFun h.star_eq z) x
  rwa [star_apply, star_trivial] at h1

variable {n L k np : ℕ} [NeZero L] [NeZero np] {Ω κ I : Type}

/-- The residual of a cell has its entries on the cell. -/
private theorem resid_entry (A : Asg L k np n Ω κ I) (F : Fr n) (nat : Ω → Fin n → Site L → ℝ)
    (ω : Ω) (j : ℕ) (i : κ) (x z : Site L) (h : ¬ (A.c.cell j x = i ∧ A.c.cell j z = i)) :
    A.res F nat ω j i x z = 0 := by
  classical
  have hs : ∀ x z, ¬ A.c.cell j z = i → cellBlock (A.c.cell j) i (A.c.V j ω i) x z = 0 := by
    intro x z hz
    simp only [cellBlock, of_apply, hz, and_false, ite_false]
  have hf : (fun t : ℝ => (Real.sqrt t)⁻¹) 0 = 0 := by simp
  have h1 : CommonJump.install (cellBlock (A.c.cell j) i (A.c.V j ω i)) (A.c.Φ j ω i) x z = 0 := by
    unfold CommonJump.install
    by_cases hz : A.c.cell j z = i
    · have hx : ¬ A.c.cell j x = i := fun hx => h ⟨hx, hz⟩
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [resid_cfc_symm, resid_cfc_supp hs hf u x hx, zero_mul]
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [resid_cfc_supp hs hf u z hz, mul_zero]
  rw [Asg.res, Matrix.sub_apply, h1, sub_zero]
  by_cases hxz : x = z
  · subst hxz
    have hx : ¬ A.c.cell j x = i := fun hx => h ⟨hx, hx⟩
    rw [diagonal_apply_eq]
    simp only [cut, hx, ite_false]
  · exact diagonal_apply_ne _ hxz

/-- The rank of a finite sum is at most the sum of the ranks. -/
private theorem resid_rank_sum {α : Type*} (S : Finset α) (T : α → Matrix (Site L) (Site L) ℝ) :
    (∑ a ∈ S, T a).rank ≤ ∑ a ∈ S, (T a).rank := by
  classical
  have hadd : ∀ X Z : Matrix (Site L) (Site L) ℝ, (X + Z).rank ≤ X.rank + Z.rank := by
    intro X Z
    have h : LinearMap.range (X + Z).mulVecLin ≤
        LinearMap.range X.mulVecLin ⊔ LinearMap.range Z.mulVecLin := by
      rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

/-- A matrix of rank zero vanishes. -/
private theorem resid_rank_zero {T : Matrix (Site L) (Site L) ℝ} (h : T.rank = 0) : T = 0 := by
  rw [← Matrix.finrank_span_range_col, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h
  ext x z
  exact congrFun (h _ ⟨z, rfl⟩) x

/-- The rank does not grow when a real matrix is read over `ℂ`. -/
private theorem resid_rank_map (T : Matrix (Site L) (Site L) ℝ) :
    (T.map Complex.ofReal).rank ≤ T.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form T
  have hmul : ∀ X Z : Matrix (Site L) (Site L) ℝ, (X * Z).map Complex.ofReal =
      X.map Complex.ofReal * Z.map Complex.ofReal := fun X Z => by
    ext x z; simp [Matrix.mul_apply]
  have hunit : ∀ X : Matrix (Site L) (Site L) ℝ, IsUnit X → IsUnit (X.map Complex.ofReal).det := by
    intro X hX
    have h1 := (Matrix.isUnit_iff_isUnit_det X).1 hX
    have h2 : (X.map Complex.ofReal).det = ((X.det : ℝ) : ℂ) :=
      (RingHom.map_det Complex.ofRealHom X).symm
    rw [h2]
    exact h1.map Complex.ofRealHom
  have h1 := congrArg (fun X : Matrix (Site L) (Site L) ℝ => (X.map Complex.ofReal).rank) h
  simp only [hmul] at h1
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hunit U hU),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hunit V hV)] at h1
  rw [h1]
  let g : Site L → ℂ := fun x => Sum.elim (fun _ => 1) (fun _ => 0) (e x)
  have h2 : (((fromBlocks 1 0 0 0 : Matrix (Fin T.rank ⊕ Fin (Fintype.card (Site L) - T.rank))
      (Fin T.rank ⊕ Fin (Fintype.card (Site L) - T.rank)) ℝ).submatrix e e).map Complex.ofReal) =
      diagonal g := by
    ext x z
    rw [Matrix.map_apply, submatrix_apply, diagonal_apply]
    by_cases hxz : x = z
    · subst hxz
      rcases hx : e x with a | a <;> simp [g, hx]
    · have h3 : e x ≠ e z := fun h => hxz (e.injective h)
      rw [ite_eq_right hxz]
      rcases hx : e x with a | a <;> rcases hz : e z with b | b <;> simp
      exact Matrix.one_apply_ne fun hab => h3 (by rw [hx, hz, hab])
  rw [h2, Matrix.rank_diagonal, Fintype.card_subtype]
  calc _ ≤ (Finset.univ.image fun a : Fin T.rank => e.symm (Sum.inl a)).card := by
        refine Finset.card_le_card fun x hx => ?_
        have h3 := (Finset.mem_filter.1 hx).2
        rcases hx' : e x with a | a
        · exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, by rw [← hx', e.symm_apply_apply]⟩
        · exact absurd (by simp [g, hx']) h3
    _ ≤ _ := Finset.card_image_le.trans (by simp)

end Cell

section Past

variable {n L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]
  {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open Classical in
/-- The two prices of an unmarked supertile from `Residuals`: the ranks of all residuals on its
fine tiles are at most `pu B_A`, and at most `pr B_A` where `B_A ≤ bmax`; the premise on the
single discrepancies follows from `tcost_le_tc` and `cost_sum`. -/
theorem price_two (F : Fr n) {Hact pr pu bmax Yo M : ℝ} (hH : 0 ≤ Hact) (hpu : 0 ≤ pu)
    (hpr : 0 ≤ pr) (q : ℕ) (As : Finset (Tl k) → Asg L k np n (GridSpace (Site L) n Ωs) κ I)
    (S : Finset (Tl q)) (A : Tl q) (hA : A ∉ S) (ω : GridSpace (Site L) n Ωs)
    (hR : Residuals F Hact pr pu bmax Yo M (smask k q S) natD (As (smask k q S)) ω) :
    let rk : ℝ := ∑ j ∈ Finset.range (F.N + 1), ∑ i ∈ (Finset.univ.filter fun x =>
      ∃ a ∈ Finset.univ.filter (InSuper k q A), InTile L k a x).image
        ((As (smask k q S)).c.cell j), (((As (smask k q S)).res F natD ω j i).rank : ℝ)
    rk ≤ pu * BA F natD Hact q As ω A ∧
      (BA F natD Hact q As ω A ≤ bmax → rk ≤ pr * BA F natD Hact q As ω A) := by
  have hs : ∑ a ∈ Finset.univ.filter (InSuper k q A), (As (smask k q S)).tc F natD Hact ω a ≤
      BA F natD Hact q As ω A := by
    convert cost_sum F natD hH q As S A ω
  have hd : Disjoint (Finset.univ.filter (InSuper k q A)) (smask k q S) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have h1 := (Finset.mem_filter.1 h1).2
    unfold smask at h2
    obtain ⟨A', hA', h2⟩ := (Finset.mem_filter.1 h2).2
    have : A = A' := Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.symm.trans h2.2))
    exact hA (this ▸ hA')
  unfold Residuals at hR
  have h := hR.2.1 _ hd
  clear hR
  dsimp only at h
  obtain ⟨h1, h2⟩ := h
  intro rk
  refine ⟨?_, fun hb => ?_⟩
  · refine le_trans (le_of_eq ?_) (le_trans h1 (mul_le_mul_of_nonneg_left hs hpu))
    exact Finset.sum_congr rfl fun j _ => by congr!
  · have h3 := h2 (fun a ha j hj hc => by
      have ha' : InSuper k q A a := (Finset.mem_filter.1 ha).2
      have e1 := tcost_le_tc (As (smask k q S)) F natD hH ω a hj hc
      exact (e1.trans (cost_dom F natD hH q As S A a ha' ω)).trans hb)
    refine le_trans (le_of_eq ?_) (le_trans h3 (mul_le_mul_of_nonneg_left hs hpr))
    exact Finset.sum_congr rfl fun j _ => by congr!

end Past

namespace Pre

variable (P : Pre)

/-- The paths of one length on the hosts of all masks: the sources of one length. -/
def PathLev (H₁ dm : ℝ) (kk : ℕ) (U : ℝ) : Prop :=
  0 < kk ∧
  ∀ mk : Finset (Tl P.k), ∃ ν : P.Ω → Site P.L → ℂ,
    (∀ ω ∈ P.Aw, IsPositiveRoot ((P.As mk).host P.Y P.F ω) 0 (P.F.bo P.Y) (ν ω)) ∧
    ∃ Elig : (Fin kk → Site P.L) → Set P.Ω,
      (∀ p : Fin kk → Site P.L, IsShortPath p →
        ∃ a : Tl P.k, (∀ s, Host.NearTile P.L P.k (ix a) (Host.tileLen P.L P.k / 4) (p s)) ∧
          Elig p = {ω | (P.As mk).Bu P.F natD P.Hact mk ω a ≤ U}) ∧
      WarmPaths (P.F.k P.F.N)
        (fun ω => Host.resp (P.F.Ko P.Y) (P.F.bo P.Y) ((P.As mk).host P.Y P.F ω) (ν ω))
        H₁ P.Y dm kk P.Aw Elig

end Pre

namespace Pre.Facts

variable {P : Pre} {lo : LowPar} {pr : CenPar} {M : ℝ}

/-- `warmData`. -/
theorem warmData (hF : P.Facts lo pr M) : WarmData (P.ret 0) (P.rs) := by
  classical
  have hB := hF.B_meas
  have hm := hF.marked_meas
  have hD := hF.Dm_meas
  let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
  have hent : ∀ x z, Measurable fun ω => P.Dm ω x z := fun x z => hD.eval_matrix
  intro A
  refine ⟨hB A, ?_, ?_, fun s => ?_⟩
  · refine choice_meas (fun ω => (P.gd ω).marked) hm
      (fun S ω => (blockResid P.tile (fun _ => 0) S (P.Dm ω)).lr A) fun S => ?_
    refine Measurable.of_eval_matrix _ fun x z => ?_
    simp only [blockResid]
    split_ifs
    · exact measurable_const
    · simp only [of_apply]
      split_ifs
      · exact hent x z
      · exact measurable_const
  · refine choice_meas (fun ω => (P.gd ω).marked) hm
      (fun S ω => (blockResid P.tile (fun _ => 0) S (P.Dm ω)).dg A) fun S => ?_
    refine Measurable.of_eval fun x => ?_
    simp only [blockResid]
    split_ifs
    · exact Complex.measurable_re.comp (hent x x)
    · exact measurable_const
  · have : {ω | (P.rs ω).cells A = s} = ⋂ x, {ω | (P.tile x = A ∧ ∃ z, P.Dm ω x z ≠ 0) ↔
        x ∈ s} := by
      ext ω
      simp only [Pre.rs, blockResid, Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
    rw [this]
    refine MeasurableSet.iInter fun x => ?_
    have h1 : MeasurableSet {ω | ∃ z, P.Dm ω x z ≠ 0} := by
      have : {ω | ∃ z, P.Dm ω x z ≠ 0} = ⋃ z, {ω | P.Dm ω x z = 0}ᶜ := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iUnion fun z =>
        (measurableSet_eq_fun (hent x z) measurable_const).compl
    by_cases hx : P.tile x = A <;> by_cases hs : x ∈ s
    · simpa [hx, hs] using h1
    · have : {ω | (P.tile x = A ∧ ∃ z, P.Dm ω x z ≠ 0) ↔ x ∈ s} =
          {ω | ∃ z, P.Dm ω x z ≠ 0}ᶜ := by
        ext ω; simp [hx, hs]
      rw [this]
      exact h1.compl
    · simp [hx, hs]
    · simp [hx, hs]

/-- The block facts on the good set, from the clauses of `Residuals` for the mask `𝒞(ω)`,
`WarmOut.site`, `N + 2 ≤ M`, `cost_sum` and the installation table of `IsAsg`. -/
theorem blocks (hF : P.Facts lo pr M) (ω : P.Ω) (hω : ω ∈ P.good) :
    let D := P.Dm ω
    let C := (P.gd ω).marked
    (∀ x z, P.tile x ≠ P.tile z → D x z = 0) ∧
    (∀ x z, P.tile x ∈ C → x ≠ z → D x z = 0) ∧ (∀ x z, ¬ 0 < P.B ω (P.tile x) → D x z = 0) ∧
    (∀ A ∉ C, ((blk P.tile D A).rank : ℝ) ≤ P.pu * P.B ω A ∧
      (P.B ω A ≤ P.bmax → ((blk P.tile D A).rank : ℝ) ≤ P.pd * P.B ω A)) ∧
    (∀ A ∈ C, ∑ x, |(P.rs ω).dg A x| ≤
      P.F.K ^ (0.02 : ℝ) * dPow M (1 / 320000) * P.B ω A) ∧
    (∀ A ∈ C, (((P.rs ω).cells A).card : ℝ) ≤ M ^ (65 : ℕ) * P.B ω A) ∧
    (∀ x z, M ^ (100 : ℕ) < (torusDist x z : ℝ) → D x z = 0) ∧
    ∀ x, ∑ z, ‖D x z‖ ≤ 3 * M ^ (100 : ℕ) := by
  classical
  intro D C
  have hq : 1 ≤ P.q := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hk1 : 1 ≤ P.k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hM : 25 ≤ M := hF.base.2
  have hY := hF.frame.2.2.2.1
  have hH := hF.price.1
  have hasg : IsAsg P.F P.Hact (P.mask ω) P.la natD (P.As (P.mask ω)) := by
    obtain ⟨_, _, _, _, ha⟩ := hF.asg
    exact ha.is _
  have hR := hF.resid ω hω.1 (P.mask ω) fun a => by
    let A : Tl P.q := (⟨_, (Host.tileOf_spec (L := P.k) hq ((a.1.val : ℕ) : ZMod P.k)).1⟩,
      ⟨_, (Host.tileOf_spec (L := P.k) hq ((a.2.val : ℕ) : ZMod P.k)).1⟩)
    exact (cost_dom P.F natD hH P.q P.As _ A a ⟨rfl, rfl⟩ ω).trans (hω.2 A)
  have hprice := fun (A : TileIndex P.q P.q) (hA : P.tl A ∉ C.image P.tl) =>
    price_two P.F hH hF.price.2.2.1.le hF.price.2.1 P.q P.As (C.image P.tl) (P.tl A) hA ω hR
  obtain ⟨T, hT⟩ : ∃ T, T = (P.As (P.mask ω)).res P.F natD ω := ⟨_, rfl⟩
  obtain ⟨cell, hcell⟩ : ∃ cell, cell = (P.As (P.mask ω)).c.cell := ⟨_, rfl⟩
  have hsup : ∀ j i x z, ¬ (cell j x = i ∧ cell j z = i) → T j i x z = 0 := fun j i x z h => by
    rw [hT]; rw [hcell] at h; exact resid_entry _ _ _ _ _ _ _ _ h
  -- the fine tile of a site
  let f : Site P.L → Tl P.k := fun x => (⟨_, (Host.tileOf_spec (L := P.L) hk1 x.1).1⟩,
    ⟨_, (Host.tileOf_spec (L := P.L) hk1 x.2).1⟩)
  have hf : ∀ x, InTile P.L P.k (f x) x := fun x => ⟨rfl, rfl⟩
  have hf' : ∀ a x, InTile P.L P.k a x → a = f x := fun a x h =>
    Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)
  have hsu : ∀ x, InSuper P.k P.q (P.tl (P.tile x)) (f x) := fun x =>
    ⟨(ZMod.val_natCast_of_lt (Host.tileOf_spec (L := P.k) hq _).1).symm,
      (ZMod.val_natCast_of_lt (Host.tileOf_spec (L := P.k) hq _).1).symm⟩
  have hsu' : ∀ A x, InSuper P.k P.q (P.tl A) (f x) → P.tile x = A := fun A x h =>
    P.tl_inj (Prod.ext (Fin.ext ((hsu x).1.symm.trans h.1)) (Fin.ext ((hsu x).2.symm.trans h.2)))
  have hct : ∀ j x z, cell j x = cell j z → P.tile x = P.tile z := fun j x z h => by
    rw [hcell] at h
    have h1 := hf' _ _ ((hasg.cells j).1 x z h (f x) (hf x))
    refine (hsu' _ _ ?_).symm
    rw [← h1]; exact hsu x
  -- the fine tiles of a supertile
  let 𝒯 : TileIndex P.q P.q → Finset (Tl P.k) := fun A =>
    Finset.univ.filter (InSuper P.k P.q (P.tl A))
  have h𝒯 : ∀ A x, (∃ a ∈ 𝒯 A, InTile P.L P.k a x) ↔ P.tile x = A := fun A x => by
    constructor
    · rintro ⟨a, ha, hx⟩
      rw [hf' a x hx] at ha
      exact hsu' A x (Finset.mem_filter.1 ha).2
    · rintro rfl
      exact ⟨f x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsu x⟩, hf x⟩
  have hmask : ∀ A ∈ C, 𝒯 A ⊆ P.mask ω := fun A hA a ha => by
    unfold Pre.mask smask
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, Finset.mem_image_of_mem _ hA,
      (Finset.mem_filter.1 ha).2⟩
  have hBA : ∀ A, P.B ω A = BA P.F natD P.Hact P.q P.As ω (P.tl A) := fun A => by
    rw [Pre.B, ite_eq_left hω]
  have hsumB : ∀ A, ∑ a ∈ 𝒯 A, (P.As (P.mask ω)).tc P.F natD P.Hact ω a ≤ P.B ω A := fun A => by
    have h1 := cost_sum P.F natD hH P.q P.As (C.image P.tl) (P.tl A) ω
    rw [hBA]
    refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h1
    ext b
    simp only [𝒯, Finset.mem_filter]
  have htc0 : ∀ a, 0 ≤ (P.As (P.mask ω)).tc P.F natD P.Hact ω a := fun a =>
    Finset.sum_nonneg fun j _ => by
      split_ifs with h
      · exact hH.trans h.le
      · exact le_rfl
  have hB0 := hF.B_nonneg ω
  -- the native matrix, the host and their difference
  have hY1 : P.Y / P.F.m.im = 1 := div_self hY.ne'
  have hN : natMat P.Y P.F (natD ω) = ctNative P.Y P.F.E (P.v₀ ω) := by
    rw [P.native_eq]
    ext x z
    have e : gridX P.F.g (1 / P.F.𝔪) (P.F.k P.F.N) (ptOf (natD ω)) = P.v₀ ω := rfl
    simp only [natMat, e, respHam', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      smul_eq_mul]
    by_cases h : x = z
    · subst h; simp; ring
    · simp [h]
  have hz : P.z₀ ω = 0 := by funext x; simp only [Pre.z₀, hω, ite_true, Pi.zero_apply]
  have hDm : D = natMat P.Y P.F (natD ω) - (P.As (P.mask ω)).host P.Y P.F ω := by
    change P.Dm ω = _
    rw [Pre.Dm, hN, hz, Pre.H₀, ite_eq_left hω]
    congr 1
    ext x z; simp [respHam']
  unfold Residuals at hR
  obtain ⟨e1, -, e3, e4⟩ := hR
  simp only [hY1, Complex.ofReal_one, one_smul] at e1 e4
  rw [← hT] at e1 e3 e4
  rw [← hcell] at e1 e3
  have hsum : ∀ x z, D x z = ((∑ j ∈ Finset.range (P.F.N + 1), T j (cell j x) x z : ℝ) : ℂ) := by
    intro x z
    rw [hDm, e1, Matrix.map_apply, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_single (cell j x) (fun i _ hi => ?_) fun h => ?_
    · exact hsup j i x z fun h => hi h.1.symm
    · refine absurd ?_ h
      exact (@Finset.mem_image _ _ (_) _ _ _).2 ⟨x, Finset.mem_univ _, rfl⟩
  have hnat : Host.RangeLe (natMat P.Y P.F (natD ω)) (M ^ 100) ∧
      Host.RowSumLe (natMat P.Y P.F (natD ω)) (2 * M ^ 100) := by
    let Z : Finset (ℕ × (Site P.L ⊕ Site P.np)) :=
      (Finset.range (P.F.N + 1) ×ˢ Finset.univ).filter
        fun p => p.2 ∈ Finset.univ.image (cell p.1)
    have h5 := e4 Z fun p hp => Nat.lt_succ_iff.1
      (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1)
    have h6 : ∑ p ∈ Z, T p.1 p.2 = ∑ j ∈ Finset.range (P.F.N + 1),
        ∑ q ∈ Finset.univ.image (cell j), T j q :=
      Finset.sum_finset_product Z _ _ fun p => by simp [Z]
    have h7 : (P.As (P.mask ω)).host P.Y P.F ω +
        (∑ p ∈ Z, T p.1 p.2).map Complex.ofReal = natMat P.Y P.F (natD ω) := by
      rw [h6, eq_comm, ← sub_eq_iff_eq_add', e1]
      congr!
    rw [← h7]
    exact h5
  have hoff : ∀ x, P.tile x ∈ C → ∀ j ≤ P.F.N, ∀ z, x ≠ z → T j (cell j x) x z = 0 :=
    fun x hx j hj z hxz =>
      (e3 (𝒯 (P.tile x)) (hmask _ hx)).1 j hj x ((h𝒯 _ x).2 rfl) z (Ne.symm hxz)
  have hl1 : ∀ 𝒮 : Finset (Tl P.k), 𝒮 ⊆ P.mask ω → ∑ j ∈ Finset.range (P.F.N + 1),
      ∑ x ∈ Finset.univ.filter (fun x => ∃ a ∈ 𝒮, InTile P.L P.k a x), |T j (cell j x) x x| ≤
        P.F.K ^ (0.02 : ℝ) * P.F.𝔟 ^ bjExp *
          ∑ a ∈ 𝒮, (P.As (P.mask ω)).tc P.F natD P.Hact ω a := fun 𝒮 h𝒮 => by
    refine le_trans (le_of_eq ?_) (e3 𝒮 h𝒮).2
    exact Finset.sum_congr rfl fun j _ => by congr!
  -- a tile with a nonzero diagonal residual is charged
  have hchg : ∀ x, P.tile x ∈ C → ∀ j ≤ P.F.N, T j (cell j x) x x ≠ 0 →
      0 < (P.As (P.mask ω)).tc P.F natD P.Hact ω (f x) := fun x hx j hj hr => by
    refine lt_of_le_of_ne (htc0 _) fun h0 => hr ?_
    have h1 := hl1 {f x} (Finset.singleton_subset_iff.2 (hmask _ hx
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsu x⟩)))
    rw [Finset.sum_singleton, ← h0, mul_zero] at h1
    have h2 := Finset.single_le_sum (f := fun j => ∑ x ∈ Finset.univ.filter
      (fun y => ∃ a ∈ ({f x} : Finset (Tl P.k)), InTile P.L P.k a y), |T j (cell j x) x x|)
      (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have hxm : x ∈ Finset.univ.filter
        (fun y => ∃ a ∈ ({f x} : Finset (Tl P.k)), InTile P.L P.k a y) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ x, f x, Finset.mem_singleton_self _, hf x⟩
    have h3 := Finset.single_le_sum (f := fun x => |T j (cell j x) x x|)
      (fun _ _ => abs_nonneg _) hxm
    exact abs_eq_zero.1 (le_antisymm (h3.trans (h2.trans h1)) (abs_nonneg _))
  -- the first two clauses
  have c1 : ∀ x z, P.tile x ≠ P.tile z → D x z = 0 := fun x z h => by
    rw [hsum, Finset.sum_eq_zero fun j _ => hsup j _ x z fun h1 => h (hct j x z h1.2.symm),
      Complex.ofReal_zero]
  have c2 : ∀ x z, P.tile x ∈ C → x ≠ z → D x z = 0 := fun x z hx hxz => by
    rw [hsum, Finset.sum_eq_zero fun j hj => hoff x hx j
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) z hxz, Complex.ofReal_zero]
  -- the ranks
  have hp : ∀ A ∉ C, (∑ j ∈ Finset.range (P.F.N + 1), ∑ i ∈
      (Finset.univ.filter fun x => P.tile x = A).image (cell j), ((T j i).rank : ℝ)) ≤
        P.pu * P.B ω A ∧ (P.B ω A ≤ P.bmax → (∑ j ∈ Finset.range (P.F.N + 1), ∑ i ∈
      (Finset.univ.filter fun x => P.tile x = A).image (cell j), ((T j i).rank : ℝ)) ≤
        P.pd * P.B ω A) := fun A hA => by
    have h1 := hprice A fun h => by
      obtain ⟨A', hA', h2⟩ := Finset.mem_image.1 h
      exact hA (P.tl_inj h2 ▸ hA')
    dsimp only at h1
    have h2 : ∀ j, (Finset.univ.filter fun x => P.tile x = A).image (cell j) =
        (Finset.univ.filter fun x => ∃ a ∈ Finset.univ.filter (InSuper P.k P.q (P.tl A)),
          InTile P.L P.k a x).image (cell j) := fun j => by
      congr 1
      ext x
      have := h𝒯 A x
      simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, this]
    simp only [h2]
    rw [hBA, hT, hcell]
    refine ⟨le_trans (le_of_eq ?_) h1.1, fun h => le_trans (le_of_eq ?_) (h1.2 h)⟩ <;>
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_image]
      rfl
  have hblk : ∀ A, blk P.tile D A = (∑ j ∈ Finset.range (P.F.N + 1), ∑ i ∈
      (Finset.univ.filter fun x => P.tile x = A).image (cell j), T j i).map Complex.ofReal := by
    intro A
    ext x z
    rw [Matrix.map_apply, Matrix.sum_apply]
    change (if P.tile x = A ∧ P.tile z = A then D x z else 0) = _
    by_cases hx : P.tile x = A
    · have h1 : ∑ j ∈ Finset.range (P.F.N + 1), (∑ i ∈
          (Finset.univ.filter fun x => P.tile x = A).image (cell j), T j i) x z =
            ∑ j ∈ Finset.range (P.F.N + 1), T j (cell j x) x z :=
        Finset.sum_congr rfl fun j _ => by
          rw [Matrix.sum_apply]
          refine Finset.sum_eq_single (cell j x) (fun i _ hi => ?_) fun h => ?_
          · exact hsup j i x z fun h => hi h.1.symm
          · exact absurd (Finset.mem_image_of_mem _
              (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)) h
      rw [h1, ← hsum]
      by_cases hz : P.tile z = A
      · rw [ite_eq_left ⟨hx, hz⟩]
      · rw [ite_eq_right fun h => hz h.2, c1 x z fun h => hz (h ▸ hx)]
    · rw [ite_eq_right fun h => hx h.1, Finset.sum_eq_zero fun j _ => ?_, Complex.ofReal_zero]
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i hi => hsup j i x z fun h => hx ?_
      obtain ⟨w, hw, hwi⟩ := Finset.mem_image.1 hi
      exact (hct j x w (h.1.trans hwi.symm)).trans (Finset.mem_filter.1 hw).2
  have hrank : ∀ A, ((blk P.tile D A).rank : ℝ) ≤ ∑ j ∈ Finset.range (P.F.N + 1), ∑ i ∈
      (Finset.univ.filter fun x => P.tile x = A).image (cell j), ((T j i).rank : ℝ) := fun A => by
    have h1 : (blk P.tile D A).rank ≤ ∑ j ∈ Finset.range (P.F.N + 1), ∑ i ∈
        (Finset.univ.filter fun x => P.tile x = A).image (cell j), (T j i).rank := by
      rw [hblk]
      exact (resid_rank_map _).trans ((resid_rank_sum _ _).trans
        (Finset.sum_le_sum fun j _ => resid_rank_sum _ _))
    exact_mod_cast h1
  -- the third clause
  have c3 : ∀ x z, ¬ 0 < P.B ω (P.tile x) → D x z = 0 := fun x z hB => by
    have hB1 : P.B ω (P.tile x) = 0 := le_antisymm (not_lt.1 hB) (hB0 _)
    by_cases hx : P.tile x ∈ C
    · by_cases hxz : x = z
      · subst hxz
        rw [hsum, Finset.sum_eq_zero fun j hj => ?_, Complex.ofReal_zero]
        by_contra h
        have h1 := hchg x hx j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) h
        have h2 := (Finset.single_le_sum (fun a _ => htc0 a)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsu x⟩)).trans (hsumB (P.tile x))
        linarith
      · exact c2 x z hx hxz
    · have h1 := (hp _ hx).1
      rw [hB1, mul_zero] at h1
      rw [hsum, Finset.sum_eq_zero fun j hj => ?_, Complex.ofReal_zero]
      have h2 := Finset.single_le_sum (f := fun j => ∑ i ∈
        (Finset.univ.filter fun y => P.tile y = P.tile x).image (cell j), ((T j i).rank : ℝ))
        (fun j _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hj
      have h3 := Finset.single_le_sum (f := fun i => ((T j i).rank : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_image_of_mem (cell j)
          (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩ :
            x ∈ Finset.univ.filter fun y => P.tile y = P.tile x))
      have h4 : (T j (cell j x)).rank = 0 := by
        have h5 : ((T j (cell j x)).rank : ℝ) ≤ 0 := h3.trans (h2.trans h1)
        exact_mod_cast le_antisymm h5 (Nat.cast_nonneg _)
      rw [resid_rank_zero h4, Matrix.zero_apply]
  have hre : ∀ x, (D x x).re = ∑ j ∈ Finset.range (P.F.N + 1), T j (cell j x) x x := fun x => by
    rw [hsum, Complex.ofReal_re]
  have hfil : ∀ A, (Finset.univ.filter fun x => ∃ a ∈ 𝒯 A, InTile P.L P.k a x) =
      Finset.univ.filter fun x => P.tile x = A := fun A =>
    Finset.filter_congr fun x _ => h𝒯 A x
  have hb0 : 0 ≤ P.F.K ^ (0.02 : ℝ) * P.F.𝔟 ^ bjExp := by
    have h1 := hF.K_pos
    have h2 : 0 ≤ P.F.𝔟 := by
      rw [hF.base.1]
      exact Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _
    positivity
  refine ⟨c1, c2, c3, fun A hA => ⟨(hrank A).trans (hp A hA).1, fun h => (hrank A).trans
    ((hp A hA).2 h)⟩, fun A hA => ?_, fun A hA => ?_, ?_, ?_⟩
  · -- the `ℓ¹` norm on a marked supertile
    have hb : P.F.𝔟 ^ bjExp = dPow M (1 / 320000) := by
      have h1 : 0 ≤ Transmission.transD M := Real.rpow_nonneg (by linarith) _
      rw [hF.base.1]
      unfold dPow
      rw [Real.rpow_one]
      norm_num [bjExp]
    have h1 := hl1 (𝒯 A) (hmask A hA)
    rw [hfil A, hb] at h1
    rw [hb] at hb0
    have h2 : ∑ x, |(P.rs ω).dg A x| ≤ ∑ x ∈ Finset.univ.filter (fun x => P.tile x = A),
        ∑ j ∈ Finset.range (P.F.N + 1), |T j (cell j x) x x| := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 : (P.rs ω).dg A x = if A ∈ C ∧ P.tile x = A then (D x x).re else 0 := by
        simp only [Pre.rs, blockResid]
        rfl
      rw [h3]
      by_cases hx : P.tile x = A
      · rw [ite_eq_left ⟨hA, hx⟩, ite_eq_left hx, hre]
        exact Finset.abs_sum_le_sum_abs _ _
      · rw [ite_eq_right fun h => hx h.2, ite_eq_right hx, abs_zero]
    rw [Finset.sum_comm] at h2
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left (hsumB A) hb0))
  · -- the sites of a marked supertile
    obtain ⟨-, -, hNM, hpow⟩ := hF.powers
    have hM64 : 0 ≤ M ^ (64 : ℕ) := by positivity
    have hcells : (P.rs ω).cells A = Finset.univ.filter fun x => P.tile x = A ∧ ∃ z, D x z ≠ 0 := by
      simp only [Pre.rs, blockResid]
      congr!
    have hx1 : ∀ x ∈ (P.rs ω).cells A, P.tile x = A ∧ ∃ j ≤ P.F.N, T j (cell j x) x x ≠ 0 := by
      intro x hx
      rw [hcells] at hx
      obtain ⟨h1, z, hz⟩ := (Finset.mem_filter.1 hx).2
      refine ⟨h1, ?_⟩
      have h2 : x = z := by
        by_contra h
        exact hz (c2 x z (h1 ▸ hA) h)
      subst h2
      by_contra h
      push Not at h
      refine hz ?_
      rw [hsum, Finset.sum_eq_zero fun j hj => h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
        Complex.ofReal_zero]
    have hone : ∀ x ∈ (P.rs ω).cells A, (1 : ℝ) ≤ M ^ (64 : ℕ) * ∑ j ∈ Finset.range (P.F.N + 1),
        (P.As (P.mask ω)).dv P.F natD ω j x ^ 2 := by
      intro x hx
      obtain ⟨h1, j, hj, hr⟩ := hx1 x hx
      have h2 := hF.site ω hω.1 (P.mask ω) j hj (f x) (hmask A hA
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 ▸ hsu x⟩)) x (hf x) (by
          rw [← hT, ← hcell]; exact hr)
      obtain ⟨h3, h4⟩ := hpow j hj
      have hclp : 0 ≤ P.F.clp j := by
        have h5 := hF.K_pos
        have h6 : 0 < P.F.𝔪 := hF.frame.2.2.1
        unfold Fr.clp Fr.bet remVar
        positivity
      have h5 : (P.F.clp j / P.F.sig j) ^ 2 ≤ (P.As (P.mask ω)).dv P.F natD ω j x ^ 2 := by
        rw [abs_mul, abs_of_pos h3] at h2
        have h6 : P.F.clp j / P.F.sig j ≤ |(P.As (P.mask ω)).dv P.F natD ω j x| := by
          rw [div_le_iff₀ h3, mul_comm]; exact h2.le
        rw [← sq_abs ((P.As (P.mask ω)).dv P.F natD ω j x)]
        exact pow_le_pow_left₀ (div_nonneg hclp h3.le) h6 2
      have h6 : M ^ (-(64 : ℝ)) * M ^ (64 : ℕ) = 1 := by
        rw [Real.rpow_neg (by linarith)]
        have h7 : M ^ (64 : ℝ) = M ^ (64 : ℕ) := by exact_mod_cast Real.rpow_natCast M 64
        rw [h7]
        exact inv_mul_cancel₀ (by positivity)
      have h7 := Finset.single_le_sum
        (f := fun j => (P.As (P.mask ω)).dv P.F natD ω j x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      calc (1 : ℝ) = M ^ (64 : ℕ) * M ^ (-(64 : ℝ)) := by rw [mul_comm, h6]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans (h5.trans h7)) hM64
    -- the sites of one fine tile
    have htile : ∀ a ∈ 𝒯 A, ((((P.rs ω).cells A).filter fun x => f x = a).card : ℝ) ≤
        M ^ (65 : ℕ) * (P.As (P.mask ω)).tc P.F natD P.Hact ω a := by
      intro a ha
      rcases (((P.rs ω).cells A).filter fun x => f x = a).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
      · rw [h0, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by positivity) (htc0 a)
      · obtain ⟨hx, hxa⟩ := Finset.mem_filter.1 hx
        obtain ⟨h1, j, hj, hr⟩ := hx1 x hx
        have hpos := hchg x (h1 ▸ hA) j hj hr
        rw [hxa] at hpos
        have hact : P.Hact < (P.As (P.mask ω)).tc P.F natD P.Hact ω a := by
          by_contra hcon
          refine hpos.ne' (Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hcon ?_)
          exact h.trans_le (tcost_le_tc _ _ _ hH _ _
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) h)
        have hstage : ∀ i ∈ Finset.range (P.F.N + 1),
            tcost P.L P.k ((P.As (P.mask ω)).dv P.F natD ω i) a ≤
              (P.As (P.mask ω)).tc P.F natD P.Hact ω a := by
          intro i hi
          by_cases h : P.Hact < tcost P.L P.k ((P.As (P.mask ω)).dv P.F natD ω i) a
          · exact tcost_le_tc _ _ _ hH _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) h
          · exact (not_lt.1 h).trans hact.le
        calc ((((P.rs ω).cells A).filter fun x => f x = a).card : ℝ)
            = ∑ x ∈ ((P.rs ω).cells A).filter fun x => f x = a, (1 : ℝ) := by simp
          _ ≤ ∑ x ∈ ((P.rs ω).cells A).filter fun x => f x = a, M ^ (64 : ℕ) *
              ∑ j ∈ Finset.range (P.F.N + 1), (P.As (P.mask ω)).dv P.F natD ω j x ^ 2 :=
              Finset.sum_le_sum fun x hx => hone x (Finset.mem_filter.1 hx).1
          _ = M ^ (64 : ℕ) * ∑ j ∈ Finset.range (P.F.N + 1),
              ∑ x ∈ ((P.rs ω).cells A).filter fun x => f x = a,
                (P.As (P.mask ω)).dv P.F natD ω j x ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ M ^ (64 : ℕ) * ∑ j ∈ Finset.range (P.F.N + 1),
              (P.As (P.mask ω)).tc P.F natD P.Hact ω a := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
                le_trans ?_ (hstage i hi)) hM64
              unfold tcost
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
                fun _ _ _ => sq_nonneg _
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2 ▸ hf y⟩
          _ = M ^ (64 : ℕ) * (((P.F.N : ℝ) + 1) * (P.As (P.mask ω)).tc P.F natD P.Hact ω a) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          _ ≤ M ^ (64 : ℕ) * (M * (P.As (P.mask ω)).tc P.F natD P.Hact ω a) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (htc0 a)) hM64
          _ = _ := by ring
    have hmaps : ∀ x ∈ (P.rs ω).cells A, f x ∈ 𝒯 A := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hx1 x hx).1 ▸ hsu x⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine (Finset.sum_le_sum htile).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsumB A) (by positivity)
  · -- the range
    intro x z hx
    rw [hDm, Matrix.sub_apply, hnat.1 x z hx, (hF.host ω hω.1 (P.mask ω)).2.1 x z hx, sub_zero]
  · -- the rows
    intro x
    calc ∑ z, ‖D x z‖ ≤ ∑ z, (‖natMat P.Y P.F (natD ω) x z‖ +
          ‖(P.As (P.mask ω)).host P.Y P.F ω x z‖) :=
          Finset.sum_le_sum fun z _ => by rw [hDm, Matrix.sub_apply]; exact norm_sub_le _ _
      _ ≤ 2 * M ^ 100 + M ^ 100 := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hnat.2 x) ((hF.host ω hω.1 (P.mask ω)).2.2 x)
      _ = _ := by ring

/-- Native minus reference is real symmetric. -/
theorem Dm_sym (hF : P.Facts lo pr M) {ω : P.Ω} (hω : ω ∈ P.good) : RealSym (P.Dm ω) := by
  have h1 := passDiagCaps_realSym (P.shift_sym P.Y P.F.E) fun x => P.Y * P.v₀ ω x
  have h2 : RealSym (P.H₀ ω) := by
    simp only [Pre.H₀, hω, ite_true]
    exact (hF.host ω hω.1 _).1
  have h3 := passDiagCaps_realSym h2 (P.z₀ ω)
  rw [← P.native_eq] at h1
  exact ⟨h1.1.sub h3.1, fun x z => by
    rw [Pre.Dm, Matrix.sub_apply, Complex.sub_im, h1.2, h3.2, sub_zero]⟩

/-- The residuals are those of (33.4) [low:I:4] at every `ω`. -/
theorem resid_ok (hF : P.Facts lo pr M) (ω : P.Ω) :
    ResidOK lo.D₂ M P.F.K P.tile (P.gd ω).marked (P.rs ω) := by
  have hM := hF.base.2
  obtain ⟨-, -, hb0, hb1, hb2⟩ := hF.price
  rw [hF.consts.2.1]
  by_cases hω : ω ∈ P.good
  · have b1 := hF.Dm_sym hω
    obtain ⟨b2, -, -, b5, b6, b7, b8, b9⟩ := hF.blocks ω hω
    exact blockResid_ok hM hb0 hb1 hb2 b1 (hF.B_nonneg ω) b2 (fun A hA => (b5 A hA).1) b6 b7
      b8 b9
  · have hD := P.Dm_bad hω
    have hB : ∀ A, P.B ω A = 0 := P.B_bad hω
    have hrank : ∀ A, blk P.tile (P.Dm ω) A = 0 := fun A => by
      ext x z; simp [blk, hD]
    have hc : ∀ A, (blockResid P.tile (P.B ω) (P.gd ω).marked (P.Dm ω)).cells A = ∅ :=
      fun A => by simp [blockResid, hD]
    refine blockResid_ok (pr := 1) hM one_pos ?_ (by linarith) ?_ (hF.B_nonneg ω) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Real.one_le_rpow (Real.one_le_rpow (by linarith) (by norm_num)) (by norm_num)
    · rw [hD]; exact ⟨Matrix.isHermitian_zero, fun _ _ => rfl⟩
    · intro x z _; rw [hD]; rfl
    · intro A _; rw [hrank, hB]; simp
    · intro A _; rw [hB]; simp [blockResid, hD]
    · intro A _; rw [hB, hc]; simp
    · intro x z _; rw [hD]; rfl
    · intro x
      rw [hD]
      simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero]
      positivity

/-- `native`, at every `ω`. -/
theorem native (hF : P.Facts lo pr M)
    (ω : P.Ω) (S : Finset (TileIndex P.q P.q)) (hS : ∀ A, A ∈ S ↔ 0 < P.B ω A) :
    ctNative P.Y P.u (P.v₀ ω) = respHam' (P.H₀ ω) (P.z₀ ω) + (P.rs ω).Δ S := by
  have h : (P.rs ω).Δ S = P.Dm ω := by
    by_cases hω : ω ∈ P.good
    · have b1 := hF.Dm_sym hω
      obtain ⟨b2, b3, b4, -⟩ := hF.blocks ω hω
      exact blockResid_sum b1 b2 b3 b4 S hS
    · have hD := P.Dm_bad hω
      refine blockResid_sum ?_ ?_ ?_ ?_ S hS <;> rw [hD]
      · exact ⟨Matrix.isHermitian_zero, fun _ _ => rfl⟩
      · exact fun _ _ _ => rfl
      · exact fun _ _ _ _ => rfl
      · exact fun _ _ _ => rfl
  rw [h, Pre.Dm, hF.frame.1, add_sub_cancel]

/-- `moment`. -/
theorem moment (hF : P.Facts lo pr M) (S : Finset (TileIndex P.q P.q)) (hS : S.Nonempty) :
    ∫⁻ ω in {ω | ∀ A ∈ S, 0 < P.B ω A},
      ENNReal.ofReal (Real.exp (lo.a₁ * ∑ A ∈ S, P.B ω A)) ∂(gridMeasure (sdLaw P.n)) ≤
        ENNReal.ofReal (P.rate ^ S.card) := by
  classical
  have h1 := hF.costs.1.2 (S.image P.tl)
  have hinj := Set.injOn_of_injective P.tl_inj (s := (S : Set (TileIndex P.q P.q)))
  rw [Finset.card_image_of_injective _ P.tl_inj] at h1
  simp only [Finset.sum_image fun a _ b _ h => P.tl_inj h, Finset.forall_mem_image] at h1
  have hgood : ∀ ω, (∀ A ∈ S, 0 < P.B ω A) → ω ∈ P.good := fun ω h => by
    by_contra hω
    obtain ⟨A, hA⟩ := hS
    exact absurd (P.B_bad hω A) (h A hA).ne'
  have hBeq : ∀ ω ∈ P.good, ∀ A, P.B ω A = BA P.F natD P.Hact P.q P.As ω (P.tl A) :=
      fun ω hω A => by
    simp only [Pre.B, hω, ite_true]
  have hms : MeasurableSet {ω : P.Ω | ∀ A ∈ S, 0 < P.B ω A} := by
    have : {ω : P.Ω | ∀ A ∈ S, 0 < P.B ω A} = ⋂ A ∈ S, {ω | 0 < P.B ω A} := by ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun A _ => measurableSet_lt measurable_const
      ((hF.B_meas A).mono (gridPast_le _) le_rfl)
  calc _ = ∫⁻ ω in {ω | ∀ A ∈ S, 0 < P.B ω A}, ENNReal.ofReal (Real.exp (1 / 16 * ∑ A ∈ S,
        BA P.F natD P.Hact P.q P.As ω (P.tl A))) ∂(gridMeasure (sdLaw P.n)) :=
        setLIntegral_congr_fun hms fun ω hω => by
          rw [hF.consts.1, Finset.sum_congr rfl fun A _ => hBeq ω (hgood ω hω) A]
    _ ≤ _ := lintegral_mono_set (fun ω (hω : ∀ A ∈ S, 0 < P.B ω A) =>
        show ∀ A ∈ S, _ from fun A hA => by
        have h2 := hω A hA
        rwa [hBeq ω (hgood ω hω)] at h2)
    _ ≤ _ := h1

/-- `warmP`. -/
theorem warmP (hF : P.Facts lo pr M) : gridMeasure (sdLaw P.n) P.goodᶜ ≤
    ENNReal.ofReal (((P.L : ℝ) ^ 2) ^ (-61 : ℝ)) := by
  obtain ⟨Hrej, lev, W, Wx, ha⟩ := hF.asg
  have h1 : P.goodᶜ ⊆ P.Awᶜ ∪ {ω | ∃ A, P.acap * P.F.K < BA P.F natD P.Hact P.q P.As ω A} := by
    intro ω hω
    by_cases h : ω ∈ P.Aw
    · right
      by_contra h2
      exact hω ⟨h, fun A => not_lt.1 fun h3 => h2 ⟨A, h3⟩⟩
    · exact Or.inl h
  have : IsProbabilityMeasure (stdGauss (Site P.L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site P.L) (sdLaw P.n)) := by
    unfold gridMeasure; infer_instance
  have h2 : gridMeasure (sdLaw P.n) P.Awᶜ = 0 :=
    (prob_compl_eq_zero_iff (gridPast_le _ _ ha.aw.1)).2 ha.aw.2
  calc _ ≤ _ := measure_mono h1
    _ ≤ _ := measure_union_le _ _
    _ ≤ 0 + _ := add_le_add h2.le hF.costs.2
    _ ≤ _ := by rw [zero_add]; exact ENNReal.ofReal_le_ofReal hF.small

/-- The costs on the good set: `0` or above `H_act`, and at most `a_cap K`. -/
theorem cost_good (hF : P.Facts lo pr M) {ω : P.Ω} (hω : ω ∈ P.good) (A : TileIndex P.q P.q) :
    (P.B ω A = 0 ∨ P.Hact < P.B ω A) ∧ P.B ω A ≤ P.acap * P.F.K := by
  have h : P.B ω A = BA P.F natD P.Hact P.q P.As ω (P.tl A) := by
    simp only [Pre.B, hω, ite_true]
  rw [h]
  exact ⟨hF.costs.1.1 ω _, hω.2 _⟩

/-- The window cost of a path is measurable in the past of `ret 0`, for any graph data of the
evolution. -/
theorem pathSum_meas (hF : P.Facts lo pr M)
    {kk : ℕ} (p : Fin kk → Site P.L) : Measurable[gridPast (P.ret 0)] fun ω =>
    P.pathSum ω p := by
  classical
  have hm := hF.marked_meas
  have hB := hF.B_meas
  let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
  exact choice_meas (fun ω => (P.gd ω).marked) hm
    (fun S ω => ∑ A ∈ Finset.univ.filter (fun A => A ∉ S ∧ ∃ i, indexDist (P.tile (p i)) A ≤ 1),
      P.B ω A) fun S => Finset.measurable_sum _ fun A _ => hB A

/-- The cost of the window of a tile near the path is at most the cost of the supertiles at
grid distance at most one from the supertiles of the path (`cost_sum`, `Host.tileStart_step`; a
supertile has at least two fine tiles per axis). -/
theorem Bu_le_pathSum (hF : P.Facts lo pr M)
    {ω : P.Ω} (hω : ω ∈ P.good) {kk : ℕ} (hk : 0 < kk) (p : Fin kk → Site P.L)
    {a : Tl P.k}
    (ha : ∀ s, Host.NearTile P.L P.k (ix a) (Host.tileLen P.L P.k / 4) (p s)) :
    (P.As (P.mask ω)).Bu P.F natD P.Hact (P.mask ω) ω a ≤ P.pathSum ω p := by
  classical
  have hq : 1 ≤ P.q := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hk1 : 1 ≤ P.k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  obtain ⟨hk4, -, -, hm, hqm, hmt⟩ := hF.super
  have hlen : 2 ≤ Host.tileLen P.k P.q := by
    unfold Host.tileLen
    rw [Nat.le_div_iff_mul_le hq]
    have h1 : P.q * ⌈Real.log M ^ 2⌉₊ ≤ P.k := by
      rw [hqm]; exact Nat.div_mul_le_self _ _
    refine le_trans ?_ h1
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  -- the supertile of a fine tile
  let su : Tl P.k → TileIndex P.q P.q := fun b =>
    (((Host.tileOf P.k P.q ((b.1.val : ℕ) : ZMod P.k) : ℕ) : ZMod P.q),
      ((Host.tileOf P.k P.q ((b.2.val : ℕ) : ZMod P.k) : ℕ) : ZMod P.q))
  have hsu : ∀ b, InSuper P.k P.q (P.tl (su b)) b := fun b =>
    ⟨(ZMod.val_natCast_of_lt (Host.tileOf_spec (L := P.k) hq _).1).symm,
      (ZMod.val_natCast_of_lt (Host.tileOf_spec (L := P.k) hq _).1).symm⟩
  have htc : ∀ b, 0 ≤ (P.As (P.mask ω)).tc P.F natD P.Hact ω b := fun b =>
    Finset.sum_nonneg fun j _ => by
      split_ifs with h
      · exact hF.price.1.trans h.le
      · exact le_rfl
  have hB : ∀ A, ∑ b : Tl P.k, (if InSuper P.k P.q (P.tl A) b then
      (P.As (P.mask ω)).tc P.F natD P.Hact ω b else 0) ≤ P.B ω A := fun A => by
    have h1 := cost_sum P.F natD hF.price.1 P.q P.As ((P.gd ω).marked.image P.tl) (P.tl A) ω
    rw [Pre.B, ite_eq_left hω, ← Finset.sum_filter]
    refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) h1
    ext b
    simp only [Finset.mem_filter]
  unfold Asg.Bu Pre.pathSum
  refine le_trans ?_ (Finset.sum_le_sum fun A _ => hB A)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  split_ifs with hb
  · obtain ⟨hbm, w, hbw, hw⟩ := hb
    have hmem : su b ∈ Finset.univ.filter (fun A => A ∉ (P.gd ω).marked ∧
        ∃ i, indexDist (P.tile (p i)) A ≤ 1) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hbm ?_, ⟨0, hk⟩, ?_⟩
      · unfold Pre.mask smask
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, Finset.mem_image_of_mem _ h, hsu b⟩
      · obtain ⟨y, hy1, hy2, hy⟩ := ha ⟨0, hk⟩
        unfold torusDist at hy
        exact max_le
          (resid_window hk4 hq hlen hy1 ((le_max_left _ _).trans hy) hbw.1 hw.1)
          (resid_window hk4 hq hlen hy2 ((le_max_right _ _).trans hy) hbw.2 hw.2)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun A =>
      if InSuper P.k P.q (P.tl A) b then (P.As (P.mask ω)).tc P.F natD P.Hact ω b else 0)
      (fun A _ => ?_) hmem)
    · exact (ite_eq_left (hsu b)).symm
    · split_ifs
      · exact htc b
      · exact le_rfl
  · refine Finset.sum_nonneg fun A _ => ?_
    split_ifs
    · exact htc b
    · exact le_rfl

/-- The gluing of the sources of the masks: `paths` for one length. -/
theorem paths_glue (hF : P.Facts lo pr M)
    (R : LegRun P.L P.n (Sd P.n)) (h0 : R.leg 0 = P.r₀) {H₁ dm : ℝ} {kk : ℕ} {U : ℝ}
    (h : P.PathLev H₁ dm kk U) :
    WarmPaths (P.ret 0) (fun ω => R.datAt ω 0 (R.ret 0)) H₁ P.Y dm kk P.good
      fun p => {ω | P.pathSum ω p ≤ U} := by
  classical
  obtain ⟨hn, h⟩ := h
  choose ν hν Elig hE hW using h
  rw [← hF.joins.2.2.2] at hW
  have hm := hF.marked_meas
  intro p hp
  refine ⟨?_, ?_⟩
  · have h1 := hF.pathSum_meas p
    let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
    exact measurableSet_le h1 measurable_const
  · choose q hqm hq using fun mk => (hW mk p hp).2
    refine ⟨fun ω => q (P.mask ω) ω, ?_, fun ω hω => ?_⟩
    · let _ : MeasurableSpace P.Ω := gridPast (P.ret 0)
      exact choice_meas (fun ω => (P.gd ω).marked) hm
        (fun S ω => q (smask P.k P.q (S.image P.tl)) ω) fun S => hqm _
    · obtain ⟨hg, hU⟩ := hω
      obtain ⟨a, ha, hEa⟩ := hE (P.mask ω) p hp
      have h1 := hq (P.mask ω) ω ⟨hg.1, by
        rw [hEa]
        exact (hF.Bu_le_pathSum hg hn p ha).trans hU⟩
      obtain ⟨ν₀, h2, h3, -⟩ := hF.start_state R h0 hg
      have h4 := h2 _ (hν (P.mask ω) ω hg.1)
      simp only [h4] at h1
      change WarmEnd (R.datAt ω 0 (R.ret 0)) _ _ _ _ _
      rw [h3]
      exact h1

end Pre.Facts

/-- The supertiles at `B₀ = 30C₁` (`Host.tileLen_bounds`, `Host.tileStart_step`). -/
theorem tiles_of (C₁ : ℝ) (hC : 4000 < 30 * C₁) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ P : Pre,
    P.k = Host.tileCount P.L (Host.tileTarget M (30 * C₁)) →
    P.q = Host.tileCount P.k ⌈Real.log M ^ 2⌉₊ → 100 ≤ P.q → (P.F.N : ℝ) + 1 ≤ 61 * Real.log M →
    SuperOK P.k P.q P.F.N ⌈Real.log M ^ 2⌉₊ ∧ ∀ A A' : TileIndex P.q P.q, ∀ x z,
      P.tile x = A → P.tile z = A' →
      ((indexDist A A' : ℝ) - 1) * (M ^ (30 * C₁) * Real.log M ^ 2) ≤ torusDist x z ∧
      (torusDist x z : ℝ) ≤ 2 * ((indexDist A A' : ℝ) + 1) * (M ^ (30 * C₁) * Real.log M ^ 2) := by
  refine ⟨Real.exp 12201, fun M hM P hk hq hq100 hN => ?_⟩
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM
  have hlog : 12201 ≤ Real.log M := (Real.le_log_iff_exp_le hM0).2 hM
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log M := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = M ^ (30 * C₁) := ⟨_, rfl⟩
  rw [← hΛ] at hlog
  have hX1 : 225 ≤ X := by
    have h1 : X = Real.exp (Λ * (30 * C₁)) := by rw [hX, hΛ, Real.rpow_def_of_pos hM0]
    have h2 : 225 ≤ Λ * (30 * C₁) := by nlinarith
    rw [h1]
    linarith [Real.add_one_le_exp (Λ * (30 * C₁))]
  have hΛ2 : 12201 * Λ ≤ Λ ^ 2 := by nlinarith
  obtain ⟨mt, hmt⟩ : ∃ mt, mt = ⌈Real.log M ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = Host.tileTarget M (30 * C₁) := ⟨_, rfl⟩
  rw [← hmt] at hq ⊢
  rw [← hN₀] at hk
  have m1 : Λ ^ 2 ≤ mt := by rw [hmt, hΛ]; exact Nat.le_ceil _
  have m2 : (mt : ℝ) < Λ ^ 2 + 1 := by rw [hmt, hΛ]; exact Nat.ceil_lt_add_one (by positivity)
  have n1 : X ≤ N₀ := by rw [hN₀, hX]; exact Nat.le_ceil _
  have n2 : (N₀ : ℝ) < X + 1 := by
    rw [hN₀, hX]; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le _)
  have mt1 : 1 ≤ mt := by
    have : (0 : ℝ) < mt := by nlinarith
    exact_mod_cast this
  have N1 : 1 ≤ N₀ := by
    have : (0 : ℝ) < N₀ := by linarith
    exact_mod_cast this
  obtain ⟨q1, -, q3, q4⟩ := Host.tileLen_bounds mt1 hq (by omega)
  have hmk : mt ≤ P.k := by
    have h1 : P.q * mt ≤ P.k := by rw [hq]; exact Nat.div_mul_le_self _ _
    nlinarith
  obtain ⟨k1, -, -, k4⟩ := Host.tileLen_bounds N1 hk (by omega)
  refine ⟨⟨hmk, hq, ?_⟩, ?_⟩
  · have h1 : ((200 * (P.F.N + 1) : ℕ) : ℝ) < mt := by
      push_cast
      rw [← hΛ] at hN
      nlinarith
    exact_mod_cast h1
  intro A A' x z hx hz
  rw [← hx, ← hz, ← hΛ, ← hX]
  have hk1 : 1 ≤ P.k := by omega
  have hq1 : 1 ≤ P.q := by omega
  obtain ⟨u1, u2⟩ := resid_axis (L := P.L) hk1 hq1 x.1 z.1
  obtain ⟨v1, v2⟩ := resid_axis (L := P.L) hk1 hq1 x.2 z.2
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Host.tileLen P.k P.q := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Host.tileLen P.L P.k := ⟨_, rfl⟩
  have u1 := (Int.cast_le (R := ℝ)).2 u1
  have u2 := (Int.cast_le (R := ℝ)).2 u2
  have v1 := (Int.cast_le (R := ℝ)).2 v1
  have v2 := (Int.cast_le (R := ℝ)).2 v2
  rw [← hℓ] at q1 q4
  rw [← hν] at k1 k4
  rw [← hℓ, ← hν] at u1 u2 v1 v2
  push_cast at u1 u2 v1 v2
  have q1' : (mt : ℝ) ≤ ℓ := by exact_mod_cast q1
  have q4' : 4 * (ℓ : ℝ) < 5 * mt := by exact_mod_cast q4
  have k1' : (N₀ : ℝ) ≤ ν := by exact_mod_cast k1
  have k4' : 4 * (ν : ℝ) < 5 * N₀ := by exact_mod_cast k4
  have hlo : X * Λ ^ 2 ≤ (ℓ : ℝ) * ν := by
    rw [mul_comm X]
    exact mul_le_mul (m1.trans q1') (n1.trans k1') (by linarith) (by positivity)
  have hlo0 : 0 ≤ X * Λ ^ 2 := by positivity
  have hhi : ((ℓ : ℝ) + 1) * (ν + 1) ≤ 2 * (X * Λ ^ 2) := by
    have h1 : (ℓ : ℝ) + 1 ≤ 1.4 * Λ ^ 2 := by nlinarith
    have h2 : (ν : ℝ) + 1 ≤ 1.4 * X := by linarith
    calc ((ℓ : ℝ) + 1) * (ν + 1) ≤ (1.4 * Λ ^ 2) * (1.4 * X) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1.96 * (X * Λ ^ 2) := by ring
      _ ≤ _ := by linarith
  have hbound : ∀ {d e : ℕ}, ((e : ℝ) - 1) * ((ℓ : ℝ) * ν) ≤ d →
      ((e : ℝ) - 1) * (X * Λ ^ 2) ≤ d := by
    intro d e h
    rcases Nat.eq_zero_or_pos e with rfl | he
    · push_cast
      have : (0 : ℝ) ≤ d := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ e := by exact_mod_cast he
      exact (mul_le_mul_of_nonneg_left hlo (by linarith)).trans h
  constructor
  · unfold indexDist torusDist
    push_cast
    rcases max_choice (cyclicDist (P.tile x).1 (P.tile z).1 : ℝ)
      (cyclicDist (P.tile x).2 (P.tile z).2 : ℝ) with h | h <;> rw [h]
    · exact (hbound u1).trans (le_max_left _ _)
    · exact (hbound v1).trans (le_max_right _ _)
  · have hD : ∀ e : ℝ, 0 ≤ e → e ≤ indexDist (P.tile x) (P.tile z) →
        (e + 1) * (((ℓ : ℝ) + 1) * (ν + 1)) ≤
          2 * ((indexDist (P.tile x) (P.tile z) : ℝ) + 1) * (X * Λ ^ 2) := by
      intro e he h
      calc (e + 1) * (((ℓ : ℝ) + 1) * (ν + 1)) ≤
            ((indexDist (P.tile x) (P.tile z) : ℝ) + 1) * (2 * (X * Λ ^ 2)) :=
            mul_le_mul (by linarith) hhi (by positivity) (by positivity)
        _ = _ := by ring
    unfold torusDist
    push_cast
    refine max_le (u2.trans (hD _ (by positivity) ?_)) (v2.trans (hD _ (by positivity) ?_))
    · unfold indexDist; push_cast; exact le_max_left _ _
    · unfold indexDist; push_cast; exact le_max_right _ _

end Anderson2D.Inner
