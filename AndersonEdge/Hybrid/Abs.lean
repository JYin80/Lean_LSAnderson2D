module

public import AndersonEdge.Hybrid.Lifted

/-!
# The two norms of the marked residual on the physical lattice

§33.2 [sub:hybrid-2], (33.2) [eq:L12]: the first and the second norm of the absolute residual above
every set of supertiles, the absolute mass `u^{1.03}` of a group of cost `O(u)`, and the local
second norm for all masks and all partial restorations.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Assign Anderson2D.Spatial Anderson2D.Stage
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {Ω : Type} {l l' : ℕ} [NeZero l] [NeZero l']

/-- (33.2) [eq:L12] with the bounds of (32.5) [eq:L10], for every set `S` of supertiles: the first
norms on the two lattices are equal, and the second norm on the physical lattice is at most
`(1 + 2η)(h²/u)B(S)`, where `h²/u = γ(1 − e^{−T})`. -/
theorem hybrid_abs {w T C : ℝ} {W : SelObj Ω l l'} (hG : HybGeom w T W) (hR : SelResid C W)
    (hu : 0 < W.u) {ω : Ω} (hω : ω ∈ W.A) (S : Finset (Tl W.q)) : open Classical in
    let X := Finset.univ.filter (W.AboveSet S)
    let X' := Finset.univ.filter (InSet l' W.k W.q S)
    ∑ x ∈ X, W.dAbs ω x = ∑ b ∈ X', W.dAbs' ω b ∧
      ∑ x ∈ X, W.dAbs ω x ≤
        W.m.im⁻¹ * W.u ^ (0.02 : ℝ) * glueBase W.u ^ bjExp * W.BS ω S ∧
      ∑ x ∈ X, W.dAbs ω x ^ 2 = ∑ b ∈ X', W.dAbs' ω b ^ 2 / fibreCard W.a₀ b ∧
      ∑ x ∈ X, W.dAbs ω x ^ 2 ≤ (1 + 2 * W.η) * (W.h ^ 2 / W.u) * W.BS ω S := by
  classical
  intro X X'
  have hX : X = Finset.univ.filter fun x => fibreSite W.a₀ x ∈ X' := by
    ext x
    simp [X, X', SelObj.AboveSet]
  have hf := lift_fibre_sum hG.map.onto (W.dAbs' ω) X'
  have h1 : ∑ x ∈ X, W.dAbs ω x = ∑ b ∈ X', W.dAbs' ω b := by
    rw [hX]
    exact hf.1
  have h3 : ∑ x ∈ X, W.dAbs ω x ^ 2 = ∑ b ∈ X', W.dAbs' ω b ^ 2 / fibreCard W.a₀ b := by
    rw [hX]
    exact hf.2.2
  have habs := hR.abs ω hω S
  have h2 : ∑ b ∈ X', W.dAbs' ω b ≤
      W.m.im⁻¹ * W.u ^ (0.02 : ℝ) * glueBase W.u ^ bjExp * W.BS ω S := habs.1
  have h4 : ∑ b ∈ X', W.dAbs' ω b ^ 2 ≤ W.h' ^ 2 / W.u * W.BS ω S := habs.2
  refine ⟨h1, h1.trans_le h2, h3, ?_⟩
  have hh' : 0 < W.h' := hG.map.mesh.1.trans_le hG.map.mesh.2.1
  have hη : W.η ≤ 1 / 2 := hG.tol
  have hη0 : 0 ≤ W.η :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hG.map.count (0, 0))) (pow_pos hh' 2)
  have hterm : ∀ b, W.dAbs' ω b ^ 2 / fibreCard W.a₀ b ≤
      (1 + 2 * W.η) * (W.h / W.h') ^ 2 * W.dAbs' ω b ^ 2 := fun b => by
    have hc := (abs_le.1 (hG.map.count b)).1
    have hhh : 0 < W.h' ^ 2 := pow_pos hh' 2
    have hn : (0 : ℝ) < fibreCard W.a₀ b := by
      refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => ?_
      rw [← h0] at hc
      nlinarith
    have hkey : 1 ≤ (1 + 2 * W.η) * (W.h / W.h') ^ 2 * fibreCard W.a₀ b := by
      rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hhh, one_mul]
      have e1 : (1 - W.η) * W.h' ^ 2 ≤ W.h ^ 2 * fibreCard W.a₀ b := by linarith
      have e2 := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ 1 + 2 * W.η by linarith)
      have e3 : 0 ≤ W.η * (1 - 2 * W.η) * W.h' ^ 2 :=
        mul_nonneg (mul_nonneg hη0 (by linarith)) hhh.le
      nlinarith
    rw [div_le_iff₀ hn]
    refine (le_mul_of_one_le_left (sq_nonneg (W.dAbs' ω b)) hkey).trans_eq ?_
    ring
  rw [h3]
  refine (Finset.sum_le_sum fun b _ => hterm b).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h4
    (mul_nonneg (by linarith) (sq_nonneg _))).trans_eq ?_
  have := hh'.ne'
  field_simp

/-- A group of supertiles of cost at most `C₀u` has absolute mass at most `u^{1.03}` and second norm
at most `√(2C₀)h`, after (33.2) [eq:L12]; the same holds for every vector `e` below the absolute
residual, in particular for every mask and every partial restoration. -/
theorem hybrid_group (C₀ : ℝ) (hC₀ : 0 < C₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (Ω : Type) (l l' : ℕ) [NeZero l] [NeZero l'] (w T C : ℝ) (W : SelObj Ω l l'), u₀ ≤ W.u →
    HybGeom w T W → SelResid C W → 1 / 8 ≤ W.m.im → ∀ ω ∈ W.A, ∀ S : Finset (Tl W.q),
    W.BS ω S ≤ C₀ * W.u → ∀ e : Site l → ℝ, (∀ x, |e x| ≤ W.dAbs ω x) → open Classical in
      let X := Finset.univ.filter (W.AboveSet S)
      ∑ x ∈ X, |e x| ≤ W.u ^ (1.03 : ℝ) ∧
        Real.sqrt (∑ x ∈ X, e x ^ 2) ≤ Real.sqrt (2 * C₀) * W.h := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max 1 (8 * C₀) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM ▸ le_max_left _ _
  have hM8 : 8 * C₀ ≤ M := hM ▸ le_max_right _ _
  refine ⟨M ^ (101 : ℕ), one_le_pow₀ hM1, ?_⟩
  intro Ω l l' _ _ w T C W hu hG hR him ω hω S hB e he
  classical
  intro X
  have hu1 : 1 ≤ W.u := (one_le_pow₀ hM1).trans hu
  have hu0 : 0 < W.u := by linarith
  obtain ⟨-, h1, -, h2⟩ := hybrid_abs hG hR hu0 hω S
  have hh : 0 < W.h := hG.map.mesh.1
  have hh' : 0 < W.h' := hh.trans_le hG.map.mesh.2.1
  have hη : W.η ≤ 1 / 2 := hG.tol
  have hη0 : 0 ≤ W.η :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hG.map.count (0, 0))) (pow_pos hh' 2)
  have hpos : 0 < (1 + 2 * W.η) * (W.h ^ 2 / W.u) :=
    mul_pos (by linarith) (div_pos (pow_pos hh 2) hu0)
  have hBS : 0 ≤ W.BS ω S := by
    refine le_of_mul_le_mul_left ?_ hpos
    rw [mul_zero]
    exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h2
  refine ⟨?_, ?_⟩
  · have hbase : glueBase W.u ^ bjExp = W.u ^ (1 / 10000 * bjExp) := by
      unfold glueBase
      rw [← Real.rpow_mul hu0.le]
    have hδ : 8 * C₀ ≤ W.u ^ (1.03 - (0.02 + 1 / 10000 * bjExp + 1) : ℝ) := by
      have hM0 : 0 ≤ M := by linarith
      have e1 : M ≤ M ^ ((101 : ℕ) * (1.03 - (0.02 + 1 / 10000 * bjExp + 1)) : ℝ) := by
        refine (Real.rpow_one M).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hM1 ?_)
        unfold bjExp
        norm_num
      rw [Real.rpow_mul hM0, Real.rpow_natCast] at e1
      refine hM8.trans (e1.trans (Real.rpow_le_rpow (pow_nonneg hM0 _) hu ?_))
      unfold bjExp
      norm_num
    have him0 : 0 < W.m.im := lt_of_lt_of_le (by norm_num) him
    have hinv : W.m.im⁻¹ ≤ 8 := by
      have := (inv_le_inv₀ him0 (by norm_num : (0 : ℝ) < 1 / 8)).2 him
      norm_num at this ⊢
      exact this
    have hp1 : 0 ≤ W.u ^ (0.02 : ℝ) := Real.rpow_nonneg hu0.le _
    have hp2 : 0 ≤ W.u ^ (1 / 10000 * bjExp) := Real.rpow_nonneg hu0.le _
    calc ∑ x ∈ X, |e x| ≤ ∑ x ∈ X, W.dAbs ω x := Finset.sum_le_sum fun x _ => he x
      _ ≤ W.m.im⁻¹ * W.u ^ (0.02 : ℝ) * glueBase W.u ^ bjExp * W.BS ω S := h1
      _ ≤ 8 * W.u ^ (0.02 : ℝ) * W.u ^ (1 / 10000 * bjExp) * (C₀ * W.u) := by
          rw [hbase]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hp1) hp2)
            hB hBS (mul_nonneg (mul_nonneg (by norm_num) hp1) hp2)
      _ = 8 * C₀ * (W.u ^ (0.02 : ℝ) * W.u ^ (1 / 10000 * bjExp) * W.u) := by ring
      _ ≤ W.u ^ (1.03 - (0.02 + 1 / 10000 * bjExp + 1) : ℝ) *
            (W.u ^ (0.02 : ℝ) * W.u ^ (1 / 10000 * bjExp) * W.u) :=
          mul_le_mul_of_nonneg_right hδ (mul_nonneg (mul_nonneg hp1 hp2) hu0.le)
      _ = W.u ^ (1.03 : ℝ) := by
          nth_rewrite 4 [← Real.rpow_one W.u]
          rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
          congr 1
          ring
  · have hsq : ∑ x ∈ X, e x ^ 2 ≤ 2 * C₀ * W.h ^ 2 := by
      calc ∑ x ∈ X, e x ^ 2 ≤ ∑ x ∈ X, W.dAbs ω x ^ 2 :=
            Finset.sum_le_sum fun x _ => sq_le_sq' (abs_le.1 (he x)).1 (abs_le.1 (he x)).2
        _ ≤ (1 + 2 * W.η) * (W.h ^ 2 / W.u) * W.BS ω S := h2
        _ ≤ 2 * (W.h ^ 2 / W.u) * (C₀ * W.u) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith)
              (div_nonneg (sq_nonneg _) hu0.le)) hB hBS
              (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hu0.le))
        _ = 2 * C₀ * W.h ^ 2 := by
            have := hu0.ne'
            field_simp
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]

/-- A run of `m` consecutive sites of an axis meets at most two tiles when `km ≤ L`, used for the
local second norm after (33.2) [eq:L12]. -/
private lemma abs_axis {L k m : ℕ} [NeZero L] (hk : 1 ≤ k) (hkm : k * m ≤ L) (t : ZMod L) :
    ((Finset.range m).image fun i : ℕ => Host.tileOf L k (t + (i : ZMod L))).card ≤ 2 := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hmL : m ≤ L := (Nat.le_mul_of_pos_left m hk).trans hkm
  refine (Finset.card_le_card (t := {Host.tileOf L k t, (Host.tileOf L k t + 1) % k})
    fun b hb => ?_).trans Finset.card_le_two
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
  rw [Finset.mem_range] at hi
  have hj0 := (Host.tileOf_spec hk t).1
  have hj1 := (Host.tileOf_spec hk (t + (i : ZMod L))).1
  have htv := ZMod.val_lt t
  have hki : k * i + k ≤ k * m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left k hi
  have hv : (t + (i : ZMod L)).val = (t.val + i) % L := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hpos : 1 ≤ k * (t.val + 1) := Nat.mul_pos hk (Nat.succ_pos _)
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases lt_or_ge (t.val + i) L with h | h
  · rw [Nat.mod_eq_of_lt h] at hv
    have e : k * (t.val + i + 1) = k * (t.val + 1) + k * i := by ring
    have a1 : Host.tileOf L k t ≤ Host.tileOf L k (t + (i : ZMod L)) := by
      unfold Host.tileOf
      rw [hv, e]
      exact Nat.div_le_div_right (by omega)
    have a2 : Host.tileOf L k (t + (i : ZMod L)) ≤ Host.tileOf L k t + 1 := by
      unfold Host.tileOf
      rw [hv, e, ← Nat.add_div_right _ hL0]
      exact Nat.div_le_div_right (by omega)
    rcases a1.eq_or_lt with a3 | a3
    · exact Or.inl a3.symm
    · have a4 : Host.tileOf L k (t + (i : ZMod L)) = Host.tileOf L k t + 1 := by omega
      right
      rw [← a4, Nat.mod_eq_of_lt hj1]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hv
    have a1 : Host.tileOf L k (t + (i : ZMod L)) = 0 := by
      unfold Host.tileOf
      rw [hv]
      refine Nat.div_eq_of_lt ?_
      have : k * (t.val + i - L + 1) ≤ k * i := Nat.mul_le_mul_left k (by omega)
      omega
    have a2 : k - 1 ≤ Host.tileOf L k t := by
      unfold Host.tileOf
      rw [Nat.le_div_iff_mul_le hL0, Nat.sub_mul, one_mul]
      have e : k * (L + 1) ≤ k * (t.val + 1) + k * i := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left k (by omega)
      rw [Nat.mul_succ] at e
      omega
    have a3 : Host.tileOf L k t + 1 = k := by omega
    right
    rw [a1, a3, Nat.mod_self]

/-- The local second norm after (33.2) [eq:L12]: a unit square meets at most four supertiles, so the
absolute residual satisfies (23.1) [eq:localdiag] with the constant `4a_cap` on the lattice of the
construction and `128a_cap` on the physical lattice; the same holds for every vector below it. -/
theorem hybrid_local {w T C acap : ℝ} {W : SelObj Ω l l'} (hG : HybGeom w T W) (hR : SelResid C W)
    (hs : ∀ a : Tl W.k, ∃! A : Tl W.q, InSuper W.k W.q A a) (hu : 0 < W.u) (ha : 0 ≤ acap) {ω : Ω}
    (hω : ω ∈ W.A) (hcap : ∀ A, W.BA ω A ≤ acap * W.u) :
    LocalDiag W.h' (4 * acap) (W.dAbs' ω) ∧ LocalDiag W.h (128 * acap) (W.dAbs ω) ∧
      ∀ e : Site l → ℝ, (∀ x, |e x| ≤ W.dAbs ω x) → LocalDiag W.h (128 * acap) e := by
  have hh' : 0 < W.h' := hG.map.mesh.1.trans_le hG.map.mesh.2.1
  have primed : LocalDiag W.h' (4 * acap) (W.dAbs' ω) := by
    intro x m _ _ hhm
    classical
    have hk : 4 ≤ W.k := hG.tiles.1
    have : NeZero W.k := ⟨by omega⟩
    have hk1 : 1 ≤ W.k := by omega
    have hmN : m ≤ Host.tileLen l' W.k := by
      exact_mod_cast le_of_mul_le_mul_left (hhm.trans hG.side) hh'
    have hkm : W.k * m ≤ l' :=
      (Nat.mul_le_mul_left W.k hmN).trans (Nat.mul_div_le l' W.k)
    obtain ⟨t, ht⟩ : ∃ t : Site l' → Tl W.k, ∀ y, InTile l' W.k (t y) y :=
      ⟨fun y => (⟨_, (Host.tileOf_spec hk1 y.1).1⟩, ⟨_, (Host.tileOf_spec hk1 y.2).1⟩),
        fun _ => ⟨rfl, rfl⟩⟩
    choose sp hsp _ using hs
    obtain ⟨S, hS⟩ : ∃ S : Finset (Tl W.q), S = (latBox x m m).image fun y => sp (t y) :=
      ⟨_, rfl⟩
    have hcard : S.card ≤ 4 := by
      have e1 : S = ((latBox x m m).image t).image sp := by
        rw [hS, Finset.image_image]
        rfl
      have e2 : (((latBox x m m).image t).image
          fun a : Tl W.k => (a.1.val, a.2.val)).card ≤ 4 := by
        have hsub : ((latBox x m m).image t).image (fun a : Tl W.k => (a.1.val, a.2.val)) ⊆
            ((Finset.range m).image fun i : ℕ => Host.tileOf l' W.k (x.1 + (i : ZMod l'))) ×ˢ
              (Finset.range m).image fun i : ℕ => Host.tileOf l' W.k (x.2 + (i : ZMod l')) := by
          intro p hp
          obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha'
          unfold latBox at hy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
          rw [Finset.mem_product] at hi ⊢
          have h3 := ht (x.1 + (i.1 : ZMod l'), x.2 + (i.2 : ZMod l'))
          exact ⟨Finset.mem_image.2 ⟨i.1, hi.1, h3.1⟩, Finset.mem_image.2 ⟨i.2, hi.2, h3.2⟩⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_product]
        exact Nat.mul_le_mul (abs_axis hk1 hkm x.1) (abs_axis hk1 hkm x.2)
      have hix : Function.Injective fun a : Tl W.k => (a.1.val, a.2.val) := fun a b h =>
        Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      rw [Finset.card_image_of_injective _ hix] at e2
      rw [e1]
      exact Finset.card_image_le.trans e2
    have hbox : latBox x m m ⊆ Finset.univ.filter (InSet l' W.k W.q S) := fun y hy => by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, sp (t y), ?_, t y, hsp _, ht y⟩
      rw [hS]
      exact Finset.mem_image.2 ⟨y, hy, rfl⟩
    have h4 : ∑ b ∈ Finset.univ.filter (InSet l' W.k W.q S), W.dAbs' ω b ^ 2 ≤
        W.h' ^ 2 / W.u * W.BS ω S := (hR.abs ω hω S).2
    have hBS : W.BS ω S ≤ 4 * (acap * W.u) := by
      refine (Finset.sum_le_card_nsmul S _ _ fun A _ => hcap A).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg ha hu.le)
    calc ∑ y ∈ latBox x m m, W.dAbs' ω y ^ 2
        ≤ ∑ y ∈ Finset.univ.filter (InSet l' W.k W.q S), W.dAbs' ω y ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hbox fun _ _ _ => sq_nonneg _
      _ ≤ W.h' ^ 2 / W.u * W.BS ω S := h4
      _ ≤ W.h' ^ 2 / W.u * (4 * (acap * W.u)) :=
          mul_le_mul_of_nonneg_left hBS (div_nonneg (sq_nonneg _) hu.le)
      _ = 4 * acap * W.h' ^ 2 := by
          have := hu.ne'
          field_simp
  have fine : LocalDiag W.h (128 * acap) (W.dAbs ω) := by
    have h := lift_localDiag hG.map hG.tol (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha) primed
    rwa [show (32 : ℝ) * (4 * acap) = 128 * acap by ring] at h
  refine ⟨primed, fine, fun e he x m hm hml hhm => ?_⟩
  exact (Finset.sum_le_sum fun y _ => sq_le_sq' (abs_le.1 (he y)).1 (abs_le.1 (he y)).2).trans
    (fine x m hm hml hhm)

end AndersonEdge
