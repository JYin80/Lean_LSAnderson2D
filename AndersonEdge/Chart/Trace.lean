module

public import AndersonEdge.Chart.Gram
public import AndersonEdge.Chart.Modes

/-!
# The diagonal restriction, Lemma 24 [lem:trace]

The comparison (28.5) [eq:P23], the return to the origin (28.6) [eq:P24], and
Lemma 24 [lem:trace].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Chart

/-! ### Parameters -/

/-- The sizes of the parameters of Lemma 24 [lem:trace]. -/
private lemma trace_par {B u₀ u M d : ℝ} {N : ℕ} (hB : 1 ≤ B) (hu : 2 ≤ u)
    (h : TracePar B u₀ u M d N) :
    4096 ≤ parK u B ∧ u ^ 2 ≤ parK u B ∧ parK u B ^ 2 ≤ N ∧ 0 < M ∧
      (parK u B ^ 2)⁻¹ / 2 ≤ parEps M N ∧ parEps M N ≤ (parK u B ^ 2)⁻¹ ∧
      (N : ℝ) ^ 2 ≤ Real.exp (13 * u) ∧ (N : ℝ) = parEps M N * Real.sqrt M := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hM : 0 < M := by linarith [h.one_le]
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have h1 : ∀ a b : ℝ, a ≤ b → u ^ a ≤ u ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hu1 hab
  have hK12 : u ^ 12 ≤ parK u B := by
    have := h1 12 (12 * B) (by linarith)
    rwa [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hK0 : 0 < parK u B := Real.rpow_pos_of_pos hu0 _
  have h4096 : (4096 : ℝ) ≤ u ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num) hu 12
    norm_num at this
    exact this
  have hK2 : parK u B ^ 2 = u ^ (24 * B) := by
    rw [parK, ← Real.rpow_mul_natCast hu0.le]
    ring_nf
  have hKN : parK u B ^ 2 ≤ N := by
    rw [hK2]
    exact (h1 _ _ (by linarith)).trans h.fine
  have hKi : u ^ (-(24 * B)) = (parK u B ^ 2)⁻¹ := by rw [hK2, Real.rpow_neg hu0.le]
  have hN1 : (1 : ℝ) ≤ N := by nlinarith
  have hle : (N : ℝ) ≤ Real.sqrt M * (parK u B ^ 2)⁻¹ := by
    have := Nat.floor_le (a := Real.sqrt M * u ^ (-(24 * B))) (by positivity)
    rwa [← h.side, hKi] at this
  have hlt : Real.sqrt M * (parK u B ^ 2)⁻¹ < N + 1 := by
    have := Nat.lt_floor_add_one (Real.sqrt M * u ^ (-(24 * B)))
    rwa [← h.side, hKi] at this
  refine ⟨h4096.trans hK12, (pow_le_pow_right₀ hu1 (by norm_num)).trans hK12, hKN, hM, ?_, ?_, ?_,
    ?_⟩
  · rw [parEps, le_div_iff₀ hs]
    linarith
  · rw [parEps, div_le_iff₀ hs]
    linarith
  · have h2 : (N : ℝ) ≤ Real.sqrt M := hle.trans (mul_le_of_le_one_right hs.le
      (inv_le_one_of_one_le₀ (by nlinarith)))
    calc (N : ℝ) ^ 2 ≤ Real.sqrt M ^ 2 := by gcongr
      _ = Real.exp (Real.log M) := by rw [Real.sq_sqrt hM.le, Real.exp_log hM]
      _ ≤ _ := Real.exp_le_exp.2 h.log_le
  · rw [parEps, div_mul_cancel₀ _ hs.ne']

/-- A power of `u` against a larger one. -/
private lemma trace_pow_le {B ℓ u a : ℝ} (hB : ℓ + 1 ≤ B) (hu : 1 ≤ u) (ha : a ≤ u) :
    a * u ^ ℓ ≤ parL u B := by
  have hu0 : 0 < u := by linarith
  calc a * u ^ ℓ ≤ u * u ^ ℓ := by gcongr
    _ = u ^ (ℓ + 1) := by rw [Real.rpow_add hu0, Real.rpow_one, mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu hB

/-- The last inequality in (28.5) [eq:P23]: the Gram signal exceeds the errors of the reading and
the size `K⁻⁶` of (27.1) [eq:P10]. -/
theorem signal_gt (ℓ C cA : ℝ) (hc : 0 < cA) : ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N : ℕ), TracePar B u₀ u M d N →
    (parK u B ^ 6)⁻¹ + C * u ^ ℓ * (parEps M N / (parK u B * parL u B)) <
      cA * (parEps M N / parK u B) * (1 + u) ^ (-(3 / 4) : ℝ) := by
  set Q : ℝ := 2 * (2 + |C|) / cA with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨max ℓ 0 + 1, fun B hB => ⟨max 2 ((Q + 1) ^ 4), fun u M d N h => ?_⟩⟩
  have hB1 : 1 ≤ B := by linarith [le_max_right ℓ 0]
  have hBℓ : ℓ + 1 ≤ B := by linarith [le_max_left ℓ 0]
  have hu2 : 2 ≤ u := (le_max_left _ _).trans h.large
  have hu0 : 0 < u := by linarith
  obtain ⟨hK, hKu, -, -, he, -, -, -⟩ := trace_par hB1 hu2 h
  have hK0 : 0 < parK u B := by linarith
  have hL0 : 0 < parL u B := Real.rpow_pos_of_pos hu0 _
  set K := parK u B
  set ε := parEps M N
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) he
  have a1 : (K ^ 6)⁻¹ ≤ ε / K * (2 / u) := by
    have h1 : (K ^ 6)⁻¹ = (K ^ 2)⁻¹ / 2 / K * (2 / K ^ 3) := by field_simp
    have h2 : u ≤ K ^ 3 := by
      have : K ≤ K ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    rw [h1]
    gcongr
  have a2 : C * u ^ ℓ * (ε / (K * parL u B)) ≤ ε / K * (|C| / u) := by
    have h1 : u ^ ℓ / parL u B ≤ 1 / u := by
      rw [div_le_div_iff₀ hL0 hu0, one_mul, mul_comm]
      exact trace_pow_le hBℓ (by linarith) le_rfl
    calc C * u ^ ℓ * (ε / (K * parL u B)) = ε / K * (C * (u ^ ℓ / parL u B)) := by
          field_simp
      _ ≤ ε / K * (|C| * (1 / u)) := by
          gcongr
          exact le_abs_self C
      _ = _ := by ring
  have a3 : (2 + |C|) / u < cA * (1 + u) ^ (-(3 / 4) : ℝ) := by
    have h14 : Q < u ^ (1 / 4 : ℝ) := by
      have h1 : (Q + 1) ^ 4 ≤ u := (le_max_right _ _).trans h.large
      have h2 : ((Q + 1) ^ 4) ^ (1 / 4 : ℝ) = Q + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    have h34 : (1 + u) ^ (3 / 4 : ℝ) ≤ 2 * u ^ (3 / 4 : ℝ) := by
      calc (1 + u) ^ (3 / 4 : ℝ) ≤ (2 * u) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 2 ^ (3 / 4 : ℝ) * u ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hu0.le
        _ ≤ 2 ^ (1 : ℝ) * u ^ (3 / 4 : ℝ) := by
            gcongr
            · norm_num
            · norm_num
        _ = _ := by rw [Real.rpow_one]
    have hp : 0 < (1 + u) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hu34 : 0 < u ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hu0 _
    have hsplit : u = u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hu0]
      norm_num
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_lt_div_iff₀ hu0 hp]
    calc (2 + |C|) * (1 + u) ^ (3 / 4 : ℝ) ≤ (2 + |C|) * (2 * u ^ (3 / 4 : ℝ)) := by gcongr
      _ = cA * (Q * u ^ (3 / 4 : ℝ)) := by
          rw [hQ]
          field_simp
      _ < cA * (u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ)) := by gcongr
      _ = cA * u := by rw [← hsplit]
  calc _ ≤ ε / K * (2 / u) + ε / K * (|C| / u) := add_le_add a1 a2
    _ = ε / K * ((2 + |C|) / u) := by ring
    _ < ε / K * (cA * (1 + u) ^ (-(3 / 4) : ℝ)) := by gcongr
    _ = _ := by ring

/-! ### Extension from the torus to the lattice -/

private lemma trace_abs_le (n : Plane) : |(n.1 : ℝ)| ≤ lenZ n ∧ |(n.2 : ℝ)| ≤ lenZ n :=
  ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (n.2 : ℝ)]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (n.1 : ℝ)])⟩

private lemma trace_len_nonneg (n : Plane) : 0 ≤ lenZ n := Real.sqrt_nonneg _

private lemma trace_len_add (m n : Plane) : lenZ (m + n) ≤ lenZ m + lenZ n := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (trace_len_nonneg _) (trace_len_nonneg _), ?_⟩
  have hm : lenZ m ^ 2 = (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hn : lenZ n ^ 2 = (n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have h : (m.1 : ℝ) * n.1 + m.2 * n.2 ≤ lenZ m * lenZ n := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (trace_len_nonneg _) (trace_len_nonneg _))
    rw [mul_pow, hm, hn]
    nlinarith [sq_nonneg ((m.1 : ℝ) * n.2 - m.2 * n.1)]
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  nlinarith

private lemma trace_len_neg (n : Plane) : lenZ (-n) = lenZ n := by simp [lenZ]

private lemma trace_len_fwd (j : Fin 2) : lenZ (fwd j) = 1 := by
  fin_cases j <;> simp [lenZ, fwd]

private lemma trace_len_finite (R : ℝ) : {n : Plane | lenZ n ≤ R}.Finite := by
  refine (Set.finite_Icc ((-⌈R⌉, -⌈R⌉) : Plane) (⌈R⌉, ⌈R⌉)).subset fun n (hn : lenZ n ≤ R) => ?_
  have h1 : |n.1| ≤ ⌈R⌉ := by
    have := ((trace_abs_le n).1.trans hn).trans (Int.le_ceil R)
    exact_mod_cast this
  have h2 : |n.2| ≤ ⌈R⌉ := by
    have := ((trace_abs_le n).2.trans hn).trans (Int.le_ceil R)
    exact_mod_cast this
  exact ⟨⟨(abs_le.1 h1).1, (abs_le.1 h2).1⟩, ⟨(abs_le.1 h1).2, (abs_le.1 h2).2⟩⟩

section Pair

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private lemma trace_lift_injective : Function.Injective (lift : Site N → Plane) := fun x y h => by
  have h1 := congrArg (fun n : Plane => (n.1 : ZMod N)) h
  have h2 := congrArg (fun n : Plane => (n.2 : ZMod N)) h
  simp only [lift, ZMod.coe_valMinAbs] at h1 h2
  exact Prod.ext h1 h2

omit [NeZero N] in
private lemma trace_toSite_lift (x : Site N) : toSite (lift x) = x := by
  simp [toSite, lift]

omit [NeZero N] in
private lemma trace_lift_zero : lift (0 : Site N) = 0 := by simp [lift]

/-- The representative of a translate of an interior site. -/
private lemma trace_lift_add {x : Site N} (hx : Inner x) {e : Plane} (he : lenZ e ≤ 1) :
    lift (x + toSite e) = lift x + e := by
  have h1 : |e.1| ≤ 1 := by exact_mod_cast (trace_abs_le e).1.trans he
  have h2 : |e.2| ≤ 1 := by exact_mod_cast (trace_abs_le e).2.trans he
  have key : ∀ (a : ZMod N) (k : ℤ), 2 * |a.valMinAbs| + 4 ≤ N → |k| ≤ 1 →
      (a + (k : ZMod N)).valMinAbs = a.valMinAbs + k := by
    intro a k ha hk
    have g1 := abs_le.1 (le_refl |a.valMinAbs|)
    have g2 := abs_le.1 hk
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by omega, by omega⟩
    rw [Int.cast_add, ZMod.coe_valMinAbs]
  exact Prod.ext (key _ _ hx.1 h1) (key _ _ hx.2 h2)

/-- A function supported at interior sites, as a finitely supported function on the lattice with
the same first norm. -/
private lemma trace_extend (δ : ℝ) (F : Site N → ℂ) (hF : ∀ x, F x ≠ 0 → Inner x) :
    ∃ G : Plane → ℂ, G.support.Finite ∧ G 0 = F 0 ∧
      h1Sq δ 0 0 G = δ ^ 2 * (∑ x, ‖F x‖ ^ 2) +
        ∑ x, ∑ j, ‖F (x + toSite (fwd j)) - F x‖ ^ 2 := by
  classical
  set G : Plane → ℂ := fun n => if lift (toSite n : Site N) = n then F (toSite n) else 0 with hG
  have hGl : ∀ x, G (lift x) = F x := fun x => by
    simp only [hG, trace_toSite_lift, ite_true]
  have hG0 : ∀ n, G n ≠ 0 → ∃ x, lift x = n ∧ F x ≠ 0 := by
    intro n hn
    simp only [hG] at hn
    split_ifs at hn with h
    · exact ⟨_, h, hn⟩
    · exact absurd rfl hn
  have hfin : (Set.range (lift : Site N → Plane)).Finite := Set.finite_range _
  have hback : ∀ (y : Site N) (j : Fin 2), F y ≠ 0 →
      lift (y + toSite (-fwd j)) = lift y + -fwd j := fun y j hy =>
    trace_lift_add (hF y hy) (by rw [trace_len_neg, trace_len_fwd])
  have hstep : ∀ (x : Site N) (j : Fin 2), G (lift x + fwd j) = F (x + toSite (fwd j)) := by
    intro x j
    by_cases h1 : lift (x + toSite (fwd j)) = lift x + fwd j
    · rw [← h1, hGl]
    · have hF0 : F (x + toSite (fwd j)) = 0 := by
        by_contra h2
        have h3 := hback _ j h2
        have h4 : x + toSite (fwd j) + toSite (-fwd j) = x := by
          simp [toSite, add_assoc]
        rw [h4] at h3
        exact h1 (by rw [h3, neg_add_cancel_right])
      rw [hF0]
      by_contra h2
      obtain ⟨y, hy, -⟩ := hG0 _ h2
      have h5 : y = x + toSite (fwd j) := by
        rw [← trace_toSite_lift y, hy]
        conv_rhs => rw [← trace_toSite_lift x]
        simp [toSite]
      exact h1 (h5 ▸ hy)
  refine ⟨G, hfin.subset fun n hn => ?_, ?_, ?_⟩
  · obtain ⟨x, hx, -⟩ := hG0 n hn
    exact ⟨x, hx⟩
  · rw [← hGl, trace_lift_zero]
  · have e1 : ∑' n, ‖G n‖ ^ 2 = ∑ x, ‖F x‖ ^ 2 := by
      rw [← (trace_lift_injective (N := N)).tsum_eq (f := fun n => ‖G n‖ ^ 2), tsum_fintype]
      · exact Finset.sum_congr rfl fun x _ => by rw [hGl]
      · intro n hn
        obtain ⟨x, hx, -⟩ := hG0 n fun h => hn (by simp [h])
        exact ⟨x, hx⟩
    have e2 : ∑' n, ∑ j, ‖G (n + fwd j) - G n‖ ^ 2 =
        ∑ x, ∑ j, ‖F (x + toSite (fwd j)) - F x‖ ^ 2 := by
      rw [← (trace_lift_injective (N := N)).tsum_eq (f := fun n => ∑ j, ‖G (n + fwd j) - G n‖ ^ 2),
        tsum_fintype]
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
          rw [hGl, hstep]
      · intro n hn
        by_contra hr
        refine hn (Finset.sum_eq_zero fun j _ => ?_)
        have g1 : G n = 0 := by
          by_contra h
          obtain ⟨x, hx, -⟩ := hG0 n h
          exact hr ⟨x, hx⟩
        have g2 : G (n + fwd j) = 0 := by
          by_contra h
          obtain ⟨y, hy, hFy⟩ := hG0 _ h
          refine hr ⟨y + toSite (-fwd j), ?_⟩
          rw [hback y j hFy, hy, add_neg_cancel_right]
        rw [g1, g2, sub_zero, norm_zero, zero_pow two_ne_zero]
    simp only [h1Sq, l2Sq, zpow_zero, Complex.ofReal_one, one_mul, e1, e2]
    ring

/-! ### The cutoff energy test -/

/-- The cutoff of §28.4 [sub:signal-4], one near the origin and supported in `K |x| ≤ 3 N / 2`. -/
private lemma trace_cut {K : ℝ} (hK : 1 ≤ K) (hKN : 2 * K ≤ N)
    (hin : ∀ x : Site N, K * lenZ (lift x) ≤ 2 * N → Inner x) :
    ∃ χ : Site N → ℝ, χ 0 = 1 ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, χ x ≠ 0 → K * lenZ (lift x) ≤ 2 * N) ∧
      ∀ x j, χ (x + toSite (fwd j)) ≠ χ x → |χ (x + toSite (fwd j)) - χ x| ≤ 2 * K / N ∧
        K * lenZ (lift x) ≤ 2 * N ∧ K * lenZ (lift (x + toSite (fwd j))) ≤ 2 * N := by
  have hN : (0 : ℝ) < N := by linarith
  set g : ℝ → ℝ := fun t => max 0 (min 1 (3 - t)) with hg
  have hgl : ∀ a b, |g a - g b| ≤ |a - b| := fun a b => by
    have h1 := neg_abs_le (a - b)
    have h2 := le_abs_self (a - b)
    have h3 := abs_nonneg (a - b)
    rw [abs_le]
    simp only [hg, max_def, min_def]
    constructor <;> split_ifs <;> linarith
  have hg0 : ∀ a, g a ≠ 0 → a ≤ 3 := fun a ha => by
    by_contra h
    exact ha (max_eq_left ((min_le_right _ _).trans (by linarith)))
  set χ : Site N → ℝ := fun x => g (2 * K * lenZ (lift x) / N) with hχ
  have hs : ∀ x, χ x ≠ 0 → K * lenZ (lift x) ≤ 3 / 2 * N := fun x hx => by
    have := hg0 _ hx
    rw [div_le_iff₀ hN] at this
    linarith
  have hstep : ∀ (x : Site N) (e : Plane), lenZ e = 1 → χ x ≠ 0 →
      |χ (x + toSite e) - χ x| ≤ 2 * K / N ∧
        K * lenZ (lift x) ≤ 2 * N ∧ K * lenZ (lift (x + toSite e)) ≤ 2 * N := by
    intro x e he hx
    have h1 := hs x hx
    have h2 : K * lenZ (lift x) ≤ 2 * N := by linarith
    have h3 := trace_lift_add (hin x h2) he.le
    have h4 : lenZ (lift x + e) ≤ lenZ (lift x) + 1 := he ▸ trace_len_add _ _
    have h5 : lenZ (lift x) ≤ lenZ (lift x + e) + 1 := by
      have := trace_len_add (lift x + e) (-e)
      rwa [add_neg_cancel_right, trace_len_neg, he] at this
    refine ⟨(hgl _ _).trans ?_, h2, ?_⟩
    · rw [h3, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hN,
        abs_of_pos (by linarith : 0 < 2 * K)]
      have : |lenZ (lift x + e) - lenZ (lift x)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by linarith) this) hN.le
    · rw [h3]
      nlinarith
  refine ⟨χ, ?_, fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun x hx => by linarith [hs x hx], fun x j hne => ?_⟩
  · simp only [hχ, hg, trace_lift_zero]
    norm_num [lenZ]
  · by_cases hx : χ x = 0
    · have hy : χ (x + toSite (fwd j)) ≠ 0 := fun h => hne (h.trans hx.symm)
      have h := hstep _ (-fwd j) (by rw [trace_len_neg, trace_len_fwd]) hy
      have e : x + toSite (fwd j) + toSite (-fwd j) = x := by simp [toSite, add_assoc]
      rw [e, abs_sub_comm] at h
      exact ⟨h.1, h.2.2, h.2.1⟩
    · exact hstep x (fwd j) (trace_len_fwd j) hx

/-- The two terms of one bond in the test against `χ² f̄`. -/
private lemma trace_bond (a b : ℝ) (z w : ℂ) :
    a ^ 2 * (star z * (z - w)).re + b ^ 2 * (star w * (w - z)).re =
      ‖(b : ℂ) * w - a * z‖ ^ 2 - (b - a) ^ 2 * (star z * w).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The cutoff energy test for (28.6) [eq:P24]. -/
private lemma trace_energy {K M d c₀ : ℝ} (hK : 1 ≤ K) (hKN : 2 * K ≤ N)
    (hin : ∀ x : Site N, K * lenZ (lift x) ≤ 2 * N → Inner x) {X : Site N → ℝ}
    (hX : GoodField c₀ X) {f : Site N → ℂ} {c : ℂ}
    (hf : ∀ x, K * lenZ (lift x) ≤ 2 * N →
      siteOp M d X f x = if x = 0 then (N : ℂ) ^ 2 * c else 0) :
    ∃ F : Site N → ℂ, F 0 = f 0 ∧ (∀ x, F x ≠ 0 → K * lenZ (lift x) ≤ 2 * N) ∧
      ∑ x, ‖F x‖ ^ 2 ≤ ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖f x‖ ^ 2 ∧
      3 / 4 * ∑ x, ∑ j, ‖F (x + toSite (fwd j)) - F x‖ ^ 2 ≤
        (8 * K ^ 2 / N ^ 2 + |d| + c₀ / (N * Real.sqrt M) + 8 * (c₀ / Real.sqrt M) ^ 2) *
          (∑ x with K * lenZ (lift x) ≤ 2 * N, ‖f x‖ ^ 2) + ‖f 0‖ * ‖c‖ := by
  classical
  obtain ⟨χ, hχ1, hχ01, hχs, hχl⟩ := trace_cut hK hKN hin
  have hN : (0 : ℝ) < N := by linarith
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set F : Site N → ℂ := fun x => (χ x : ℂ) * f x with hF
  set g : Site N → ℝ := fun x => if K * lenZ (lift x) ≤ 2 * N then ‖f x‖ ^ 2 else 0 with hg
  have hgS : ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖f x‖ ^ 2 = ∑ x, g x := Finset.sum_filter _ _
  rw [hgS]
  set S := ∑ x, g x with hS
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [hg]
    split_ifs <;> positivity
  have hshift : ∀ (h : Site N → ℝ) (e : Site N), ∑ x, h (x + e) = ∑ x, h x := fun h e =>
    Equiv.sum_comp (Equiv.addRight e) h
  have hFn : ∀ x, ‖F x‖ ^ 2 = χ x ^ 2 * ‖f x‖ ^ 2 := fun x => by
    rw [hF, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hFg : ∀ x, ‖F x‖ ^ 2 ≤ g x := by
    intro x
    rw [hFn]
    by_cases h : χ x = 0
    · rw [h]
      simpa using hg0 x
    · simp only [hg, hχs x h, ite_true]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ01 x).1 (hχ01 x).2)
  have hFS : ∑ x, ‖F x‖ ^ 2 ≤ S := Finset.sum_le_sum fun x _ => hFg x
  have hF0 : 0 ≤ ∑ x, ‖F x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  refine ⟨F, by simp [hF, hχ1], fun x hx => hχs x fun h => hx (by simp [hF, h]), hFS, ?_⟩
  -- the test
  set V : Site N → ℝ := fun x => d + X x / Real.sqrt M with hV
  set T : Site N → Site N → ℝ := fun e x => χ x ^ 2 * (star (f x) * (f x - f (x + e))).re with hT
  have hpt : ∀ x, (∑ i, T (toSite (unitStep i)) x) - V x * ‖F x‖ ^ 2 =
      if x = 0 then (star (f 0) * c).re else 0 := by
    intro x
    by_cases h : χ x = 0
    · have hx0 : x ≠ 0 := fun h0 => by
        rw [h0, hχ1] at h
        exact one_ne_zero h
      simp [hT, hFn, h, hx0]
    · have h1 := hf x (hχs x h)
      have h2 : (∑ i, (f x - f (x + toSite (unitStep i)))) - (V x : ℂ) * f x =
          if x = 0 then c else 0 := by
        refine mul_left_cancel₀ (pow_ne_zero 2 hNc) (h1.trans ?_)
        split_ifs <;> simp
      have h3 := congrArg (fun z => χ x ^ 2 * (star (f x) * z).re) h2
      have h4 : (star (f x) * ((V x : ℂ) * f x)).re = V x * ‖f x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      simp only [mul_sub, Complex.sub_re, h4, Finset.mul_sum, Complex.re_sum] at h3
      simp only [hT, hFn, mul_sub, Complex.sub_re]
      rw [show V x * (χ x ^ 2 * ‖f x‖ ^ 2) = χ x ^ 2 * (V x * ‖f x‖ ^ 2) by ring, h3]
      split_ifs with h5
      · rw [h5, hχ1]
        ring
      · simp
  have hsum := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hpt x
  rw [Finset.sum_ite_eq' Finset.univ (0 : Site N), ite_eq_left (Finset.mem_univ _),
    Finset.sum_sub_distrib] at hsum
  -- the bonds
  have hbond : ∀ e : Site N, ∑ x, (T e x + T (-e) x) =
      ∑ x, (‖F (x + e) - F x‖ ^ 2 - (χ (x + e) - χ x) ^ 2 * (star (f x) * f (x + e)).re) := by
    intro e
    rw [Finset.sum_add_distrib, ← hshift (T (-e)) e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hT, hF, add_neg_cancel_right]
    exact trace_bond _ _ _ _
  have hfour : ∑ x, ∑ i, T (toSite (unitStep i)) x =
      ∑ j, ∑ x, (T (toSite (fwd j)) x + T (-toSite (fwd j)) x) := by
    have e1 : (toSite (unitStep 0) : Site N) = toSite (fwd 0) := by simp [toSite, unitStep, fwd]
    have e2 : (toSite (unitStep 1) : Site N) = -toSite (fwd 0) := by simp [toSite, unitStep, fwd]
    have e3 : (toSite (unitStep 2) : Site N) = toSite (fwd 1) := by simp [toSite, unitStep, fwd]
    have e4 : (toSite (unitStep 3) : Site N) = -toSite (fwd 1) := by simp [toSite, unitStep, fwd]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, e1, e2, e3, e4, Finset.sum_add_distrib]
    ring
  have hcut : ∀ j, ∑ x, (χ (x + toSite (fwd j)) - χ x) ^ 2 *
      (star (f x) * f (x + toSite (fwd j))).re ≤ (2 * K / N) ^ 2 * S := by
    intro j
    have h1 : ∀ x, (χ (x + toSite (fwd j)) - χ x) ^ 2 * (star (f x) * f (x + toSite (fwd j))).re ≤
        (2 * K / N) ^ 2 * ((g x + g (x + toSite (fwd j))) / 2) := by
      intro x
      by_cases h : χ (x + toSite (fwd j)) = χ x
      · rw [h, sub_self, zero_pow two_ne_zero, zero_mul]
        have := hg0 x
        have := hg0 (x + toSite (fwd j))
        positivity
      · obtain ⟨h2, h3, h4⟩ := hχl x j h
        simp only [hg, h3, h4, ite_true]
        have h5 : (star (f x) * f (x + toSite (fwd j))).re ≤
            (‖f x‖ ^ 2 + ‖f (x + toSite (fwd j))‖ ^ 2) / 2 := by
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul, norm_star]
          nlinarith [sq_nonneg (‖f x‖ - ‖f (x + toSite (fwd j))‖)]
        have h6 : (χ (x + toSite (fwd j)) - χ x) ^ 2 ≤ (2 * K / N) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        exact (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right h6 (by positivity))
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hshift g]
    ring
  -- the field
  obtain ⟨-, a, Z₁, Z₂, ha, hZ, hXZ⟩ := hX
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans ha
  set t : ℝ := 1 / Real.sqrt M with ht
  have ht0 : 0 ≤ t := by positivity
  have hdiv : ∀ (Z : Site N → ℝ) (j : Fin 2), (∀ x, |Z x| ≤ c₀) →
      ∑ x, t * (Z (x + toSite (fwd j)) - Z x) * ‖F x‖ ^ 2 ≤
        1 / 4 * (∑ x, ‖F (x + toSite (fwd j)) - F x‖ ^ 2) + 4 * (t * c₀) ^ 2 * S := by
    intro Z j hZ
    set e : Site N := toSite (fwd j)
    have h1 : ∑ x, t * (Z (x + e) - Z x) * ‖F x‖ ^ 2 =
        ∑ x, t * Z (x + e) * (‖F x‖ ^ 2 - ‖F (x + e)‖ ^ 2) := by
      have h2 := hshift (fun x => t * Z x * ‖F x‖ ^ 2) e
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [h2]
    have h3 : ∀ x, t * Z (x + e) * (‖F x‖ ^ 2 - ‖F (x + e)‖ ^ 2) ≤
        1 / 4 * ‖F (x + e) - F x‖ ^ 2 + 2 * (t * c₀) ^ 2 * (g x + g (x + e)) := by
      intro x
      have h4 : |‖F x‖ - ‖F (x + e)‖| ≤ ‖F (x + e) - F x‖ := by
        rw [norm_sub_rev]
        exact abs_norm_sub_norm_le _ _
      have h5 : |t * Z (x + e)| ≤ t * c₀ := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_mul_of_nonneg_left (hZ _) ht0
      have h6 : t * Z (x + e) * (‖F x‖ ^ 2 - ‖F (x + e)‖ ^ 2) ≤
          t * c₀ * (‖F (x + e) - F x‖ * (‖F x‖ + ‖F (x + e)‖)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul (t * Z (x + e)), sq_sub_sq, abs_mul (‖F x‖ + ‖F (x + e)‖),
          abs_of_nonneg (by positivity : 0 ≤ ‖F x‖ + ‖F (x + e)‖), mul_comm (‖F x‖ + ‖F (x + e)‖)]
        gcongr
      have h7 := hFg x
      have h8 := hFg (x + e)
      have h9 : (t * c₀) ^ 2 * (‖F x‖ + ‖F (x + e)‖) ^ 2 ≤
          (t * c₀) ^ 2 * (2 * (g x + g (x + e))) := by
        gcongr
        nlinarith [sq_nonneg (‖F x‖ - ‖F (x + e)‖)]
      nlinarith [sq_nonneg (‖F (x + e) - F x‖ / 2 - t * c₀ * (‖F x‖ + ‖F (x + e)‖))]
    rw [h1]
    refine (Finset.sum_le_sum fun x _ => h3 x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      hshift g]
    ring
  have hfield : ∑ x, V x * ‖F x‖ ^ 2 ≤ (|d| + c₀ / (N * Real.sqrt M)) * S +
      (1 / 4 * (∑ j, ∑ x, ‖F (x + toSite (fwd j)) - F x‖ ^ 2) + 8 * (t * c₀) ^ 2 * S) := by
    have e1 : (toSite (fwd 0) : Site N) = (1, 0) := by simp [toSite, fwd]
    have e2 : (toSite (fwd 1) : Site N) = (0, 1) := by simp [toSite, fwd]
    have h1 := hdiv Z₁ 0 fun x => (hZ x).1
    have h2 := hdiv Z₂ 1 fun x => (hZ x).2
    have h3 : ∑ x, V x * ‖F x‖ ^ 2 = (d + t * a / N) * (∑ x, ‖F x‖ ^ 2) +
        ((∑ x, t * (Z₁ (x + toSite (fwd 0)) - Z₁ x) * ‖F x‖ ^ 2) +
          ∑ x, t * (Z₂ (x + toSite (fwd 1)) - Z₂ x) * ‖F x‖ ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h4 : X x = a / N + (Z₁ (x + (1, 0)) - Z₁ x + (Z₂ (x + (0, 1)) - Z₂ x)) := by
        have := hXZ x
        field_simp
        linarith
      rw [e1, e2]
      simp only [hV]
      rw [h4, div_eq_mul_one_div _ (Real.sqrt M), ← ht]
      ring
    have h5 : d + t * a / N ≤ |d| + c₀ / (N * Real.sqrt M) := by
      have h6 : t * a / N ≤ t * c₀ / N := by
        gcongr
        exact (le_abs_self a).trans ha
      have h7 : t * c₀ / N = c₀ / (N * Real.sqrt M) := by
        rw [ht]
        ring
      linarith [le_abs_self d]
    have h8 : (d + t * a / N) * ∑ x, ‖F x‖ ^ 2 ≤ (|d| + c₀ / (N * Real.sqrt M)) * S :=
      (mul_le_mul_of_nonneg_right h5 hF0).trans
        (mul_le_mul_of_nonneg_left hFS (by positivity))
    rw [h3, Fin.sum_univ_two]
    linarith
  have hsrc : (star (f 0) * c).re ≤ ‖f 0‖ * ‖c‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
  rw [hfour] at hsum
  simp only [hbond, Finset.sum_sub_distrib] at hsum
  have hc2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcut j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc2
  rw [Finset.sum_comm]
  have e5 : (8 * K ^ 2 / N ^ 2 + |d| + c₀ / (N * Real.sqrt M) + 8 * (c₀ / Real.sqrt M) ^ 2) * S =
      ((2 : ℕ) : ℝ) * ((2 * K / N) ^ 2 * S) + (|d| + c₀ / (N * Real.sqrt M)) * S +
        8 * (t * c₀) ^ 2 * S := by
    rw [ht]
    push_cast
    ring
  rw [e5]
  linarith

omit [NeZero N] in
/-- The sites of the disk `|x| ≤ 2 / K` are interior. -/
private lemma trace_disk_inner {K : ℝ} (hK : 8 ≤ K) (hN : (8 : ℝ) ≤ N) {x : Site N}
    (hx : K * lenZ (lift x) ≤ 2 * N) : Inner x := by
  have h1 : 4 * lenZ (lift x) ≤ N := by nlinarith [trace_len_nonneg (lift x)]
  have h2 : ∀ k : ℤ, |(k : ℝ)| ≤ lenZ (lift x) → 2 * |k| + 4 ≤ N := by
    intro k hk
    have : ((2 * |k| + 4 : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  exact ⟨h2 _ (trace_abs_le _).1, h2 _ (trace_abs_le _).2⟩

end Pair

/-- Young's inequality at the end of the proof of (28.6) [eq:P24]. -/
private lemma trace_absorb {Cp u y q z : ℝ} (hCp : 0 < Cp) (hu : 1 ≤ u) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hz : 0 ≤ z) (h : y ^ 2 ≤ Cp ^ 2 * (8 * u) * (13 * q ^ 2 + 4 / 3 * (y * z))) :
    y ≤ (11 * Cp + 11 * Cp ^ 2) * u * (q + z) := by
  have hu0 : 0 < u := by linarith
  have hP0 : 0 ≤ 11 * Cp * u * q := by positivity
  have hQ0 : 0 ≤ 11 * Cp ^ 2 * u * z := by positivity
  have hPQ : y ^ 2 ≤ (11 * Cp * u * q) ^ 2 + 11 * Cp ^ 2 * u * z * y := by
    have h2 : Cp ^ 2 * u * q ^ 2 ≤ Cp ^ 2 * u ^ 2 * q ^ 2 := by
      gcongr
      nlinarith
    have h3 : 0 ≤ Cp ^ 2 * u * q ^ 2 := by positivity
    have h4 : 0 ≤ Cp ^ 2 * u * (y * z) := by positivity
    linarith
  have hyPQ : y ≤ 11 * Cp * u * q + 11 * Cp ^ 2 * u * z := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : 0 ≤ Cp ^ 2 * u * q := by positivity
  have h2 : 0 ≤ Cp * u * z := by positivity
  linarith

/-- The return to the prescribed site, (28.6) [eq:P24]. -/
theorem return_le : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ C₀ : ℝ, ∃ C B₁ : ℝ, 0 < C ∧ ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → ∀ (f : Site N → ℂ) (c : ℂ),
    (∀ x, parK u B * lenZ (lift x) ≤ 2 * N →
      siteOp M d X f x = if x = 0 then (N : ℂ) ^ 2 * c else 0) →
    ‖f 0‖ ≤ C * u ^ ℓ * (parK u B * Real.sqrt (((N : ℝ) ^ 2)⁻¹ *
      ∑ x with parK u B * lenZ (lift x) ≤ 2 * N, ‖f x‖ ^ 2) + ‖c‖) := by
  obtain ⟨Cp, hCp, hpoint⟩ := point_le
  refine ⟨1, zero_le_one, fun C₀ => ⟨11 * Cp + 11 * Cp ^ 2, 1, by positivity,
    fun B hB => ⟨max 2 |C₀|, fun u M d N _ hT X hX f c hf => ?_⟩⟩⟩
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hT.large
  have hu0 : 0 < u := by linarith
  have hCu : C₀ ≤ u := (le_abs_self _).trans ((le_max_right _ _).trans hT.large)
  obtain ⟨hK, hKu, hKN2, hM, -, hε, hN13, hNe⟩ := trace_par hB hu2 hT
  set K := parK u B
  set ε := parEps M N
  have hK0 : 0 < K := by linarith
  have hKN : 4096 * K ≤ N := by nlinarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hc₀ : 0 ≤ C₀ * u ^ 2 := by
    obtain ⟨-, a, _, _, ha, -⟩ := hX
    exact (abs_nonneg _).trans ha
  obtain ⟨F, hF0, hFs, hFS, hE⟩ := trace_energy (by linarith) (by linarith)
    (fun x hx => trace_disk_inner (by linarith) (by linarith) hx) hX hf
  obtain ⟨G, hGf, hG0, hGh⟩ := trace_extend (K / N) F fun x hx =>
    trace_disk_inner (by linarith) (by linarith) (hFs x hx)
  set S := ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖f x‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set s := ((N : ℝ) ^ 2)⁻¹ * S with hs'
  have hs0 : 0 ≤ s := by positivity
  have hSs : S = N ^ 2 * s := by
    rw [hs']
    field_simp
  have hKi : (K ^ 2)⁻¹ * K ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hε0 : 0 ≤ ε := div_nonneg hN0.le hs.le
  have hεc : ε * (C₀ * u ^ 2) ≤ 1 := by
    have h1 : C₀ * u ^ 2 ≤ K ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hCu (sq_nonneg u)]
    calc ε * (C₀ * u ^ 2) ≤ (K ^ 2)⁻¹ * K ^ 2 := by gcongr
      _ = 1 := hKi
  have hεc0 : 0 ≤ ε * (C₀ * u ^ 2) := mul_nonneg hε0 hc₀
  have hdN : |d| * N ^ 2 ≤ 1 := by
    have h1 : |d| * N ^ 2 = |d| * M * ε ^ 2 := by
      rw [hNe, mul_pow, Real.sq_sqrt hM.le]
      ring
    have h2 : ε ^ 2 ≤ (K ^ 2)⁻¹ ^ 2 := pow_le_pow_left₀ hε0 hε 2
    have h3 : 2 * u ≤ (K ^ 2) ^ 2 := by
      have g1 : 2 * u ≤ K := by nlinarith
      have g2 : K ≤ (K ^ 2) ^ 2 := by
        rw [← pow_mul]
        exact le_self_pow₀ (by linarith) (by norm_num)
      linarith
    rw [h1]
    calc |d| * M * ε ^ 2 ≤ (K ^ 2) ^ 2 * (K ^ 2)⁻¹ ^ 2 := by
          gcongr
          exact hT.shift_le.trans h3
      _ = 1 := by rw [← mul_pow, mul_comm, hKi, one_pow]
  have hE' : ∑ x, ∑ j, ‖F (x + toSite (fwd j)) - F x‖ ^ 2 ≤
      12 * K ^ 2 * s + 4 / 3 * (‖f 0‖ * ‖c‖) := by
    have h1 : (8 * K ^ 2 / N ^ 2 + |d| + C₀ * u ^ 2 / (N * Real.sqrt M) +
        8 * (C₀ * u ^ 2 / Real.sqrt M) ^ 2) * S =
        (8 * K ^ 2 + |d| * N ^ 2 + ε * (C₀ * u ^ 2) + 8 * (ε * (C₀ * u ^ 2)) ^ 2) * s := by
      rw [hSs, show ε = N / Real.sqrt M from rfl]
      field_simp
    rw [h1] at hE
    have h2 : (ε * (C₀ * u ^ 2)) ^ 2 ≤ 1 := pow_le_one₀ hεc0 hεc
    have h3 : (8 * K ^ 2 + |d| * N ^ 2 + ε * (C₀ * u ^ 2) + 8 * (ε * (C₀ * u ^ 2)) ^ 2) * s ≤
        9 * K ^ 2 * s := by
      gcongr
      nlinarith
    linarith
  have hh1 : h1Sq (K / N) 0 0 G ≤ 13 * K ^ 2 * s + 4 / 3 * (‖f 0‖ * ‖c‖) := by
    have h1 : (K / N) ^ 2 * ∑ x, ‖F x‖ ^ 2 ≤ K ^ 2 * s := by
      calc (K / N) ^ 2 * ∑ x, ‖F x‖ ^ 2 ≤ (K / N) ^ 2 * S := by gcongr
        _ = _ := by
          rw [hs']
          field_simp
    rw [hGh]
    linarith
  have hlog : 1 + Real.log (1 / (K / N)) ≤ 8 * u := by
    have h1 : Real.log (1 / (K / N)) ≤ Real.log N := by
      refine Real.log_le_log (by positivity) ?_
      rw [one_div_div]
      exact div_le_self hN0.le (by linarith)
    have h2 : 2 * Real.log N ≤ 13 * u := by
      have := Real.log_le_log (by positivity) hN13
      rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hKNle : K / N ≤ 1 := (div_le_one hN0).2 (by linarith)
  have hlog0 : 0 ≤ 1 + Real.log (1 / (K / N)) := by
    have : 0 ≤ Real.log (1 / (K / N)) := Real.log_nonneg (by
      rw [one_div_div, le_div_iff₀ hK0]
      linarith)
    linarith
  have hp := hpoint (K / N) (by positivity) hKNle G hGf 0
  rw [hG0, hF0] at hp
  set y := ‖f 0‖
  have hy0 : 0 ≤ y := norm_nonneg _
  have hh0 : 0 ≤ h1Sq (K / N) 0 0 G := by
    rw [hGh]
    positivity
  have hsq : y ^ 2 ≤ Cp ^ 2 * (8 * u) * (13 * K ^ 2 * s + 4 / 3 * (y * ‖c‖)) := by
    calc y ^ 2 ≤ (Cp * Real.sqrt (1 + Real.log (1 / (K / N))) *
          Real.sqrt (h1Sq (K / N) 0 0 G)) ^ 2 := by gcongr
      _ = Cp ^ 2 * (1 + Real.log (1 / (K / N))) * h1Sq (K / N) 0 0 G := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hlog0, Real.sq_sqrt hh0]
      _ ≤ _ := by gcongr
  have e1 : K ^ 2 * s = (K * Real.sqrt s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hs0]
  rw [mul_assoc 13, e1] at hsq
  rw [Real.rpow_one]
  exact trace_absorb hCp (by linarith) hy0 (by positivity) (norm_nonneg _) hsq

/-! ### The lower bound of the diagonal, §28.3 [sub:signal-3] -/

private lemma trace_l2_add {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    Real.sqrt (∑ i ∈ s, ‖f i‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, ‖g i‖ ^ 2) + Real.sqrt (∑ i ∈ s, ‖g i - f i‖ ^ 2) := by
  have hg : 0 ≤ ∑ i ∈ s, ‖g i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 ≤ ∑ i ∈ s, ‖g i - f i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖g i‖) fun i => ‖g i - f i‖
  have h2 : ∑ i ∈ s, ‖f i‖ ^ 2 ≤
      ∑ i ∈ s, (‖g i‖ ^ 2 + 2 * (‖g i‖ * ‖g i - f i‖) + ‖g i - f i‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : ‖f i‖ ≤ ‖g i‖ + ‖g i - f i‖ := by
      have := norm_sub_le (g i) (g i - f i)
      rwa [sub_sub_cancel] at this
    calc ‖f i‖ ^ 2 ≤ (‖g i‖ + ‖g i - f i‖) ^ 2 := by gcongr
      _ = _ := by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  rw [add_sq, Real.sq_sqrt hg, Real.sq_sqrt hd]
  linarith

/-- The size of the Gram signal, before the comparison (28.5) [eq:P23]. -/
private lemma trace_gram_size {cA ca u K V m R CJ : ℝ} (hcA : 0 < cA) (hca : 0 < ca) (hu : 1 ≤ u)
    (hK : 0 < K) (hCJ : 0 < CJ) (hV : 1 / (2 * CJ) ≤ V) (hm : ca * (K / 2) ^ 2 / u ≤ m)
    (hR : cA * m * (1 + u) ^ (-(1 / 2) : ℝ) * V ^ 2 ≤ R) :
    K ^ 2 / 4 * (Real.sqrt (cA * ca) / CJ * (1 / K) * (1 + u) ^ (-(3 / 4) : ℝ)) ≤ Real.sqrt R := by
  have hu0 : 0 < u := by linarith
  have h1u : 0 < 1 + u := by linarith
  set p : ℝ := (1 + u) ^ (-(3 / 4) : ℝ) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos h1u _
  have hh : 0 < (1 + u) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos h1u _
  have hp2 : p ^ 2 ≤ 1 / u * (1 + u) ^ (-(1 / 2) : ℝ) := by
    have h1 : p ^ 2 = (1 + u)⁻¹ * (1 + u) ^ (-(1 / 2) : ℝ) := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul h1u.le, ← Real.rpow_neg_one,
        ← Real.rpow_add h1u]
      norm_num
    rw [h1, one_div u]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hu0 (by linarith)) hh.le
  refine Real.le_sqrt_of_sq_le (le_trans ?_ hR)
  calc (K ^ 2 / 4 * (Real.sqrt (cA * ca) / CJ * (1 / K) * p)) ^ 2 =
        cA * (ca * (K / 2) ^ 2) * p ^ 2 * (1 / (2 * CJ)) ^ 2 := by
        have h2 : Real.sqrt (cA * ca) ^ 2 = cA * ca := Real.sq_sqrt (by positivity)
        have h3 : (K ^ 2 / 4 * (Real.sqrt (cA * ca) / CJ * (1 / K) * p)) ^ 2 =
            Real.sqrt (cA * ca) ^ 2 * (K / 4 / CJ * p) ^ 2 := by
          field_simp
        rw [h3, h2]
        ring
    _ ≤ cA * (ca * (K / 2) ^ 2) * (1 / u * (1 + u) ^ (-(1 / 2) : ℝ)) * V ^ 2 := by gcongr
    _ = cA * (ca * (K / 2) ^ 2 / u) * (1 + u) ^ (-(1 / 2) : ℝ) * V ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- The size `K⁻⁶` of (27.1) [eq:P10] is excluded: the contradiction after (28.5) [eq:P23]. -/
private lemma trace_diag_ge {A cA : ℝ} (hA : 20 < A) (hcA : 0 < cA) (C₀ ℓ₀ : ℝ) :
    ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B → ∃ u₀ : ℝ,
    ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∀ X : Site N → ℝ, GoodField (C₀ * u ^ 2) X → GramGood cA A B u X →
    ∀ (w : Site N → Plane → ℂ) (a : Plane → ℂ),
    Loc A B u M d (C₀ * u ^ ℓ₀ / parK u B) X w a → ((parK u B ^ 6)⁻¹) ^ 2 ≤ diagSq w := by
  obtain ⟨ℓj, CJ, hℓj, hCJ, hj⟩ := joint_approx ℓ₀
  obtain ⟨Cj, Bj, hCj, hj⟩ := hj A C₀ hA
  obtain ⟨ℓr, hℓr, hr⟩ := upper_reading ℓ₀
  obtain ⟨Cr, Br, hCr, hr⟩ := hr A C₀ hA
  obtain ⟨ca, Ca, hca, hCa, hcard⟩ := annulus_card
  obtain ⟨Bs, hs⟩ := signal_gt (ℓr + ℓj) (Cr * (1 + 3 * Cj)) (Real.sqrt (cA * ca) / CJ)
    (by positivity)
  refine ⟨max (max Bj Br) (max Bs (ℓj + 1)), fun B hB => ?_⟩
  obtain ⟨u₁, hj⟩ := hj B ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
  obtain ⟨u₂, hr⟩ := hr B ((le_max_right _ _).trans ((le_max_left _ _).trans hB))
  obtain ⟨u₃, hs⟩ := hs B ((le_max_left _ _).trans ((le_max_right _ _).trans hB))
  have hBℓ : ℓj + 1 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hB1 : 1 ≤ B := by linarith
  refine ⟨max (max u₁ u₂) (max u₃ (max 2 (max (4 * Cj) (2 * Ca)))),
    fun u M d N _ hT X hX hG w a hL => ?_⟩
  have hle := hT.large
  simp only [max_le_iff] at hle
  obtain ⟨⟨hu1, hu2⟩, hu3, h2, h4C, h2C⟩ := hle
  have hT' : ∀ v, v ≤ u → TracePar B v u M d N := fun v hv => { hT with large := hv }
  obtain ⟨hK, hKu, hKN2, hM, hεl, hε, -, -⟩ := trace_par hB1 h2 hT
  have hsig := hs u M d N (hT' _ hu3)
  obtain ⟨c, q, hc, h1c, h1q, -, hV⟩ := hj u M d N (hT' _ hu1) X hX w a hL
  have hread := hr u M d N (hT' _ hu2) X hX w a hL c q hc
  have hu0 : 0 < u := by linarith
  by_contra hlt
  push Not at hlt
  have hmesh : (N : ℝ) * parMesh u B N = parK u B / 2 := by
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    unfold parMesh
    field_simp
  have hδ0 : 0 < parMesh u B N := by
    have h1 : 0 < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
    unfold parMesh
    have : 0 < parK u B := by linarith
    positivity
  have hδ4 : parMesh u B N ≤ 1 / 4 := by
    have h1 : 0 < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
    unfold parMesh
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hKC : Ca * u ≤ N * parMesh u B N := by
    rw [hmesh]
    nlinarith
  have hΛ := (hcard N u (parMesh u B N) h2 hδ0 hδ4 hKC).1
  rw [hmesh] at hΛ
  set K := parK u B with hKdef
  set L := parL u B with hLdef
  set ε := parEps M N with hεdef
  set δ := parMesh u B N with hδdef
  set J := parDeg A u with hJdef
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := Real.rpow_pos_of_pos hu0 _
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hεl
  have hLK : L ≤ K := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hD0 : 0 ≤ diagSq w :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hDK : Real.sqrt (diagSq w) < (K ^ 6)⁻¹ := (Real.sqrt_lt' (by positivity)).2 hlt
  have hDL : Real.sqrt (diagSq w) ≤ L⁻¹ := by
    refine hDK.le.trans (inv_anti₀ hL0 (hLK.trans ?_))
    exact le_self_pow₀ (by linarith) (by norm_num)
  have hDL2 : diagSq w ≤ (L ^ 2)⁻¹ := by
    rw [← Real.sq_sqrt hD0, ← inv_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hDL 2
  have huj : 0 < u ^ ℓj := Real.rpow_pos_of_pos hu0 _
  have huj1 : 1 ≤ u ^ ℓj := Real.one_le_rpow (by linarith) hℓj
  have hur : 0 < u ^ ℓr := Real.rpow_pos_of_pos hu0 _
  -- the coefficients are not small
  have hjL : Cj * u ^ ℓj * L⁻¹ ≤ 1 / 4 := by
    have := trace_pow_le hBℓ (by linarith) h4C
    rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith
  set V := Real.sqrt ((∑ κ, coefSq J (c κ)) + coefSq J q / ε ^ 2) with hVdef
  have hV2 : 1 / (2 * CJ) ≤ V := by
    have h3 : Cj * u ^ ℓj * (L⁻¹ + Real.sqrt (diagSq w)) ≤ Cj * u ^ ℓj * (L⁻¹ + L⁻¹) := by
      gcongr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsc : coefSq J (fun l => q l / ε) = coefSq J q / ε ^ 2 := by
    unfold coefSq
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hε0.le]
  have hcs : ∀ c : ℤ → ℂ, 0 ≤ coefSq J c := fun c => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGr := hG c (fun l => q l / ε) hc.1
  rw [← hJdef, hsc] at hGr
  have hVsq : (∑ κ, coefSq J (c κ)) + coefSq J q / ε ^ 2 = V ^ 2 :=
    (Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun κ _ => hcs _)
      (div_nonneg (hcs q) (sq_nonneg _)))).symm
  rw [hVsq] at hGr
  have hsize := trace_gram_size hcA hca (by linarith) hK0 hCJ hV2 hΛ hGr
  -- the errors
  have hE1 : Real.sqrt (∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (lowErr δ J w c κ)) ≤
      2 * (Cj * u ^ ℓj) * L⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1c.trans ?_⟩
    calc (Cj * u ^ ℓj) ^ 2 * ((L ^ 2)⁻¹ + diagSq w) ≤
          (Cj * u ^ ℓj) ^ 2 * ((L ^ 2)⁻¹ + (L ^ 2)⁻¹) := by gcongr
      _ ≤ (Cj * u ^ ℓj) ^ 2 * (4 * (L ^ 2)⁻¹) := by
          gcongr
          have : 0 ≤ (L ^ 2)⁻¹ := by positivity
          linarith
      _ = _ := by
          rw [← inv_pow]
          ring
  have hE2 : Real.sqrt (h1Sq δ 1 0 fun n => a n - harmPoly J q (latPt δ n)) ≤
      Cj * u ^ ℓj * ε / K := Real.sqrt_le_iff.2 ⟨by positivity, h1q⟩
  have hKL : K⁻¹ ≤ L⁻¹ := inv_anti₀ hL0 hLK
  have herr : Cr * u ^ ℓr * (ε / K ^ 2 +
      ε / K * Real.sqrt (∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (lowErr δ J w c κ)) +
      1 / K * Real.sqrt (h1Sq δ 1 0 fun n => a n - harmPoly J q (latPt δ n))) ≤
      Cr * (1 + 3 * Cj) * u ^ (ℓr + ℓj) * (ε / (K * L)) := by
    have g1 : ε / K ^ 2 ≤ u ^ ℓj * (ε / K * L⁻¹) := by
      calc ε / K ^ 2 = 1 * (ε / K * K⁻¹) := by
            field_simp
        _ ≤ _ := by gcongr
    have g2 : 1 / K * (Cj * u ^ ℓj * ε / K) ≤ Cj * u ^ ℓj * (ε / K * L⁻¹) := by
      calc 1 / K * (Cj * u ^ ℓj * ε / K) = Cj * u ^ ℓj * (ε / K * K⁻¹) := by
            field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ Cr * u ^ ℓr * (u ^ ℓj * (ε / K * L⁻¹) + ε / K * (2 * (Cj * u ^ ℓj) * L⁻¹) +
          Cj * u ^ ℓj * (ε / K * L⁻¹)) := by
          have g3 := (mul_le_mul_of_nonneg_left hE2 (by positivity : 0 ≤ 1 / K)).trans g2
          have g4 := mul_le_mul_of_nonneg_left hE1 (by positivity : 0 ≤ ε / K)
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add g1 g4) g3) (by positivity)
      _ = _ := by
          rw [Real.rpow_add hu0]
          field_simp
          ring
  -- the readings
  set row := rowRead δ u B J X c fun l => q l / ε with hrow
  have hpar : Real.sqrt (∑ κ ∈ annulus N u δ, ‖block w κ 0‖ ^ 2) ≤ Real.sqrt (diagSq w) := by
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _).trans (le_of_eq ?_))
    exact block_parseval w 0
  have hrows : Real.sqrt (∑ κ ∈ annulus N u δ, ‖((4 * ε / K ^ 2 : ℝ) : ℂ) * row κ‖ ^ 2) =
      4 * ε / K ^ 2 * Real.sqrt (∑ κ ∈ annulus N u δ, ‖row κ‖ ^ 2) := by
    have h3 : ∀ κ, ‖((4 * ε / K ^ 2 : ℝ) : ℂ) * row κ‖ ^ 2 =
        (4 * ε / K ^ 2) ^ 2 * ‖row κ‖ ^ 2 := fun κ => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl fun κ _ => h3 κ, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have htri := trace_l2_add (annulus N u δ) (fun κ => ((4 * ε / K ^ 2 : ℝ) : ℂ) * row κ)
    fun κ => block w κ 0
  rw [hrows] at htri
  have hsize' := mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 4 * ε / K ^ 2)
  have hsize2 : 4 * ε / K ^ 2 * (K ^ 2 / 4 * (Real.sqrt (cA * ca) / CJ * (1 / K) *
      (1 + u) ^ (-(3 / 4) : ℝ))) =
      Real.sqrt (cA * ca) / CJ * (ε / K) * (1 + u) ^ (-(3 / 4) : ℝ) := by
    field_simp
  rw [hsize2] at hsize'
  linarith [hread.trans herr]

/-! ### The return, §28.4 [sub:signal-4] -/

/-- A sum over sites of values of a finitely supported function on the lattice. -/
private lemma trace_sum_le {ι : Type*} (s : Finset ι) {g : Plane → ℝ} (hg : g.support.Finite)
    (hg0 : ∀ n, 0 ≤ g n) {φ : ι → Plane} (hφ : Function.Injective φ) :
    ∑ x ∈ s, g (φ x) ≤ ∑' n, g n := by
  classical
  rw [← Finset.sum_image (f := g) fun x _ y _ h => hφ h]
  exact (summable_of_hasFiniteSupport hg).sum_le_tsum _ fun n _ => hg0 n

private lemma trace_wgt_ge {δ : ℝ} (hδ : 0 ≤ δ) {n : Plane} (h : δ * lenZ n ≤ 2) (z : ℂ) :
    ‖z‖ ^ 2 ≤ Real.exp 3 ^ 2 * (wgt δ n ^ (1 : ℤ) * ‖z‖) ^ 2 := by
  have h0 : 0 ≤ δ * lenZ n := mul_nonneg hδ (trace_len_nonneg n)
  have h1 : Real.sqrt (1 + (δ * lenZ n) ^ 2) ≤ 3 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h2 : 1 ≤ Real.exp 3 * wgt δ n := by
    rw [wgt, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  rw [zpow_one, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) h2) 2

private lemma trace_supp_finite {δ U : ℝ} (hδ : 0 < δ) {f : Plane → ℂ}
    (hf : ∀ n, U < δ * lenZ n → f n = 0) :
    (fun n => (wgt δ n ^ (1 : ℤ) * ‖f n‖) ^ 2).support.Finite := by
  refine (trace_len_finite (U / δ)).subset fun n hn => ?_
  by_contra h
  refine hn ?_
  have h1 : U / δ < lenZ n := not_le.1 h
  rw [div_lt_iff₀ hδ, mul_comm] at h1
  simp [hf n h1]

section Pair

variable {N : ℕ} [NeZero N]

private lemma trace_loc_mono {A B u M d Γ Γ' : ℝ} (hΓ : Γ ≤ Γ') {X : Site N → ℝ}
    {w : Site N → Plane → ℂ} {a : Plane → ℂ} (h : Loc A B u M d Γ X w a) :
    Loc A B u M d Γ' X w a := by
  obtain ⟨c, e, h1, h2⟩ := h.eq_sum
  obtain ⟨c', e', h1', h2'⟩ := h.eq_diff
  obtain ⟨r, h3, h4, h5⟩ := h.eq_slot
  exact ⟨h.symm, h.supp_pair, h.supp_slot, h.normal,
    ⟨c, e, fun t p => (h1 t p).trans hΓ, h2⟩, ⟨c', e', fun t p => (h1' t p).trans hΓ, h2'⟩,
    ⟨r, h3, h4.trans (add_le_add_left (mul_le_mul_of_nonneg_right hΓ (Real.sqrt_nonneg _)) _),
      h5⟩⟩

omit [NeZero N] in
private lemma trace_good_mono {c c' : ℝ} (hc : c ≤ c') {X : Site N → ℝ} (h : GoodField c X) :
    GoodField c' X := by
  obtain ⟨h1, a, Z₁, Z₂, ha, hZ, hX⟩ := h
  exact ⟨fun x => (h1 x).trans hc, a, Z₁, Z₂, ha.trans hc,
    fun x => ⟨(hZ x).1.trans hc, (hZ x).2.trans hc⟩, hX⟩

/-- The profile on the disk `|x| ≤ 2 / K`. -/
private lemma trace_slot {K U t D : ℝ} (hK : 0 < K) {a : Plane → ℂ}
    (ha : ∀ n, U < K / (2 * N) * lenZ n → a n = 0) (ht : l2Sq (K / (2 * N)) 1 a ≤ t ^ 2)
    {v : Site N → ℂ} (hv : ∀ x, K * lenZ (lift x) ≤ 2 * N → v x = D * a (lift x)) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖v x‖ ^ 2 ≤
      (2 * Real.exp 3 * t * D / K) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set δ := K / (2 * N) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖v x‖ ^ 2 ≤ D ^ 2 * (Real.exp 3 ^ 2 *
      ∑ x : Site N with K * lenZ (lift x) ≤ 2 * N,
        (wgt δ (lift x) ^ (1 : ℤ) * ‖a (lift x)‖) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx' := (Finset.mem_filter.1 hx).2
    have h2 : δ * lenZ (lift x) ≤ 2 := by
      rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    rw [hv x hx', norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (trace_wgt_ge hδ0.le h2 _) (sq_nonneg _)
  have h2 := trace_sum_le (Finset.univ.filter fun x : Site N => K * lenZ (lift x) ≤ 2 * N)
    (trace_supp_finite hδ0 ha) (fun n => sq_nonneg _) trace_lift_injective
  unfold l2Sq at ht
  set T := ∑' n, (wgt δ n ^ (1 : ℤ) * ‖a n‖) ^ 2
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ x : Site N with K * lenZ (lift x) ≤ 2 * N, ‖v x‖ ^ 2 ≤
        ((N : ℝ) ^ 2)⁻¹ * (D ^ 2 * (Real.exp 3 ^ 2 * T)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        gcongr
    _ = (2 * Real.exp 3 * D / K) ^ 2 * (δ ^ 2 * T) := by
        rw [hδ]
        field_simp
    _ ≤ (2 * Real.exp 3 * D / K) ^ 2 * t ^ 2 := by gcongr
    _ = _ := by ring

/-- The pair function on the disk `|x|, |y| ≤ 2 / K`. -/
private lemma trace_pair {K U D : ℝ} (hK : 0 < K) {w : Site N → Plane → ℂ}
    (hw : ∀ x n, U < K / (2 * N) * lenZ n → w x n = 0) (ht : pairL2Sq (K / (2 * N)) 1 w ≤ 1)
    {W : Site N → Site N → ℂ} (hW : ∀ x y, K * lenZ (lift x) ≤ 2 * N →
      K * lenZ (lift y) ≤ 2 * N → W x y = D * w x (lift x - lift y)) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ x with K * lenZ (lift x) ≤ 2 * N,
        (((N : ℝ) ^ 2)⁻¹ * ∑ y with K * lenZ (lift y) ≤ 2 * N, ‖W x y‖ ^ 2) ≤
      (2 * Real.exp 3 * D / K) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set δ := K / (2 * N) with hδ
  have hδ0 : 0 < δ := by positivity
  set T : Site N → ℝ := fun x => ∑' n, (wgt δ n ^ (1 : ℤ) * ‖w x n‖) ^ 2 with hT
  have hT0 : ∀ x, 0 ≤ T x := fun x => tsum_nonneg fun n => sq_nonneg _
  have h1 : ∀ x, K * lenZ (lift x) ≤ 2 * N →
      ∑ y with K * lenZ (lift y) ≤ 2 * N, ‖W x y‖ ^ 2 ≤ D ^ 2 * (Real.exp 3 ^ 2 * T x) := by
    intro x hx
    have h2 : ∑ y with K * lenZ (lift y) ≤ 2 * N, ‖W x y‖ ^ 2 ≤ D ^ 2 * (Real.exp 3 ^ 2 *
        ∑ y : Site N with K * lenZ (lift y) ≤ 2 * N,
          (wgt δ (lift x - lift y) ^ (1 : ℤ) * ‖w x (lift x - lift y)‖) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hy' := (Finset.mem_filter.1 hy).2
      have h3 : lenZ (lift x - lift y) ≤ lenZ (lift x) + lenZ (lift y) := by
        have := trace_len_add (lift x) (-lift y)
        rwa [trace_len_neg, ← sub_eq_add_neg] at this
      have h4 : δ * lenZ (lift x - lift y) ≤ 2 := by
        rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h3 hK.le
        linarith
      rw [hW x y hx hy', norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left (trace_wgt_ge hδ0.le h4 _) (sq_nonneg _)
    refine h2.trans ?_
    have h5 := trace_sum_le (Finset.univ.filter fun y : Site N => K * lenZ (lift y) ≤ 2 * N)
      (trace_supp_finite hδ0 (hw x)) (fun n => sq_nonneg _)
      (φ := fun y => lift x - lift y) fun y y' h => trace_lift_injective (sub_right_injective h)
    gcongr
  have h2 : ∑ x with K * lenZ (lift x) ≤ 2 * N, T x ≤ ∑ x, T x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hT0 x
  have ht' : (δ / N) ^ 2 * ∑ x, T x ≤ 1 := ht
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ x : Site N with K * lenZ (lift x) ≤ 2 * N,
          (((N : ℝ) ^ 2)⁻¹ * ∑ y with K * lenZ (lift y) ≤ 2 * N, ‖W x y‖ ^ 2) ≤
        ((N : ℝ) ^ 2)⁻¹ * ∑ x : Site N with K * lenZ (lift x) ≤ 2 * N,
          (((N : ℝ) ^ 2)⁻¹ * (D ^ 2 * (Real.exp 3 ^ 2 * T x))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (h1 x (Finset.mem_filter.1 hx).2) (by positivity)
    _ = (2 * Real.exp 3 * D / K) ^ 2 *
          ((δ / N) ^ 2 * ∑ x : Site N with K * lenZ (lift x) ≤ 2 * N, T x) := by
        simp only [← Finset.mul_sum]
        rw [hδ]
        field_simp
    _ ≤ (2 * Real.exp 3 * D / K) ^ 2 * 1 := by
        gcongr
        exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ht'
    _ = _ := mul_one _

/-- The three uses of (28.6) [eq:P24]: for `W` in each variable and for `v`. -/
private lemma trace_return {K R q : ℝ} (hK : 1 ≤ K) (hR : 0 ≤ R) (hq : 0 ≤ q)
    {W : Site N → Site N → ℂ} {v : Site N → ℂ} (hsymm : ∀ x y, W x y = W y x)
    (hW : ∀ y, K * lenZ (lift y) ≤ 2 * N → ‖W 0 y‖ ≤ R * (K * Real.sqrt (((N : ℝ) ^ 2)⁻¹ *
      ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖W x y‖ ^ 2) + ‖v y‖))
    (hv : ‖v 0‖ ≤ R * (K * Real.sqrt (((N : ℝ) ^ 2)⁻¹ *
      ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖v x‖ ^ 2)))
    (hWq : ((N : ℝ) ^ 2)⁻¹ * ∑ x with K * lenZ (lift x) ≤ 2 * N,
      (((N : ℝ) ^ 2)⁻¹ * ∑ y with K * lenZ (lift y) ≤ 2 * N, ‖W x y‖ ^ 2) ≤ q ^ 2)
    (hvq : ((N : ℝ) ^ 2)⁻¹ * ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖v x‖ ^ 2 ≤ q ^ 2) :
    ‖W 0 0‖ ≤ 3 * R ^ 2 * K * (K * q) := by
  have h0 : K * lenZ (lift (0 : Site N)) ≤ 2 * N := by
    rw [trace_lift_zero]
    simp [lenZ]
  have hv0 : ‖v 0‖ ≤ R * (K * q) := hv.trans (by
    gcongr
    exact Real.sqrt_le_iff.2 ⟨hq, hvq⟩)
  set n : Site N → ℝ := fun y => ((N : ℝ) ^ 2)⁻¹ *
    ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖W x y‖ ^ 2 with hn
  have hn0 : ∀ y, 0 ≤ n y := fun y =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hns : ((N : ℝ) ^ 2)⁻¹ * ∑ y with K * lenZ (lift y) ≤ 2 * N, n y ≤ q ^ 2 := by
    refine le_trans (le_of_eq ?_) hWq
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    exact congrArg _ (Finset.sum_congr rfl fun x _ => by rw [hsymm])
  have h1 : ∀ y, K * lenZ (lift y) ≤ 2 * N →
      ‖W y 0‖ ^ 2 ≤ 2 * R ^ 2 * (K ^ 2 * n y + ‖v y‖ ^ 2) := by
    intro y hy
    rw [hsymm]
    calc ‖W 0 y‖ ^ 2 ≤ (R * (K * Real.sqrt (n y) + ‖v y‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hW y hy) 2
      _ ≤ R ^ 2 * (2 * ((K * Real.sqrt (n y)) ^ 2 + ‖v y‖ ^ 2)) := by
          rw [mul_pow]
          gcongr
          exact add_sq_le
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (hn0 y)]
          ring
  have h2 : n 0 ≤ (2 * R * (K * q)) ^ 2 := by
    calc n 0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ y with K * lenZ (lift y) ≤ 2 * N,
          2 * R ^ 2 * (K ^ 2 * n y + ‖v y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y hy => h1 y (Finset.mem_filter.1 hy).2) (by positivity)
      _ = 2 * R ^ 2 * (K ^ 2 * (((N : ℝ) ^ 2)⁻¹ * ∑ y with K * lenZ (lift y) ≤ 2 * N, n y) +
          ((N : ℝ) ^ 2)⁻¹ * ∑ x with K * lenZ (lift x) ≤ 2 * N, ‖v x‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ 2 * R ^ 2 * (K ^ 2 * q ^ 2 + K ^ 2 * q ^ 2) := by
          have : q ^ 2 ≤ K ^ 2 * q ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hK)
          have h4 := mul_le_mul_of_nonneg_left hns (sq_nonneg K)
          exact mul_le_mul_of_nonneg_left (add_le_add h4 (hvq.trans this)) (by positivity)
      _ = _ := by ring
  have h3 : Real.sqrt (n 0) ≤ 2 * R * (K * q) := Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
  calc ‖W 0 0‖ ≤ R * (K * (2 * R * (K * q)) + R * (K * q)) := (hW 0 h0).trans (by gcongr)
    _ = 2 * R ^ 2 * K * (K * q) + 1 * (R ^ 2 * (K * q)) := by ring
    _ ≤ 2 * R ^ 2 * K * (K * q) + K * (R ^ 2 * (K * q)) := by gcongr
    _ = _ := by ring

end Pair

/-- The bound at the origin for a localized pair with the lower bound of the diagonal. -/
private lemma trace_undo {A B u M d Γ R D : ℝ} {N : ℕ} [NeZero N] (hK : 8 ≤ parK u B)
    (hN : (8 : ℝ) ≤ N) (hε0 : 0 < parEps M N) (hε : parEps M N ≤ 1) (hR : 0 ≤ R) (hD : 0 ≤ D)
    {X : Site N → ℝ} {W : Site N → Site N → ℂ} {v : Site N → ℂ} (hS : SymmSol A u M d X W v)
    (hret : ∀ (f : Site N → ℂ) (c : ℂ), (∀ x, parK u B * lenZ (lift x) ≤ 2 * N →
        siteOp M d X f x = if x = 0 then (N : ℂ) ^ 2 * c else 0) →
      ‖f 0‖ ≤ R * (parK u B * Real.sqrt (((N : ℝ) ^ 2)⁻¹ *
        ∑ x with parK u B * lenZ (lift x) ≤ 2 * N, ‖f x‖ ^ 2) + ‖c‖))
    {w : Site N → Plane → ℂ} {a : Plane → ℂ} (hL : Loc A B u M d Γ X w a)
    (hw0 : ∀ x, ‖w x 0‖ * D ≤ ‖W x x‖)
    (hw : ∀ x y, parK u B * lenZ (lift x) ≤ 2 * N → parK u B * lenZ (lift y) ≤ 2 * N →
      W x y = D * w x (lift x - lift y))
    (ha : ∀ x, parK u B * lenZ (lift x) ≤ 2 * N → v x = D * a (lift x))
    (hdiag : ((parK u B ^ 6)⁻¹) ^ 2 ≤ diagSq w) :
    ‖W 0 0‖ ≤ 6 * Real.exp 3 * R ^ 2 * parK u B ^ 7 *
      Real.sqrt (((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖W x x‖ ^ 2) := by
  have hin : ∀ x : Site N, parK u B * lenZ (lift x) ≤ 2 * N → Inner x := fun x hx =>
    trace_disk_inner hK hN hx
  set K := parK u B with hKdef
  have hK0 : 0 < K := by linarith
  have hmesh : parMesh u B N = K / (2 * N) := by rw [parMesh, hKdef]
  have hnorm := hL.normal
  have hsw := hL.supp_pair
  have hsa := hL.supp_slot
  rw [hmesh] at hnorm hsw hsa
  have hp0 := Real.sqrt_nonneg (pairL2Sq (K / (2 * N)) 1 w)
  have hl0 := mul_nonneg (inv_nonneg.2 hε0.le) (Real.sqrt_nonneg (l2Sq (K / (2 * N)) 1 a))
  have hpw : pairL2Sq (K / (2 * N)) 1 w ≤ 1 := by
    have := (Real.sqrt_le_iff.1 (by linarith : Real.sqrt (pairL2Sq (K / (2 * N)) 1 w) ≤ 1)).2
    rwa [one_pow] at this
  have hla : l2Sq (K / (2 * N)) 1 a ≤ 1 ^ 2 := by
    have h1 : (parEps M N)⁻¹ * Real.sqrt (l2Sq (K / (2 * N)) 1 a) ≤ 1 := by linarith
    rw [inv_mul_le_iff₀ hε0, mul_one] at h1
    exact (Real.sqrt_le_iff.1 (h1.trans hε)).2
  have h1 := trace_pair hK0 hsw hpw hw
  have h2 := trace_slot hK0 hsa hla ha
  rw [mul_one] at h2
  have hbound := trace_return (by linarith) hR (by positivity) hS.symm
    (fun y hy => hret (fun x => W x y) (v y) fun x hx => hS.eq_pair x y (hin x hx) (hin y hy))
    (by
      have := hret v 0 fun x hx => by rw [hS.eq_slot x (hin x hx), mul_zero, ite_self]
      rwa [norm_zero, add_zero] at this) h1 h2
  set T := Real.sqrt (((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖W x x‖ ^ 2)
  have hDT : D ≤ K ^ 6 * T := by
    have h3 : (K ^ 6)⁻¹ * D ≤ T := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ((K ^ 6)⁻¹ * D) ^ 2 = ((K ^ 6)⁻¹) ^ 2 * D ^ 2 := mul_pow _ _ _
        _ ≤ diagSq w * D ^ 2 := by gcongr
        _ = ((N : ℝ) ^ 2)⁻¹ * ∑ x, (‖w x 0‖ * D) ^ 2 := by
            simp only [diagSq, mul_pow, ← Finset.sum_mul]
            ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
            exact pow_le_pow_left₀ (by positivity) (hw0 x) 2
    rwa [inv_mul_le_iff₀ (by positivity)] at h3
  calc ‖W 0 0‖ ≤ 3 * R ^ 2 * K * (K * (2 * Real.exp 3 * D / K)) := hbound
    _ = 6 * Real.exp 3 * R ^ 2 * K * D := by
        field_simp
        ring
    _ ≤ 6 * Real.exp 3 * R ^ 2 * K * (K ^ 6 * T) := by gcongr
    _ = _ := by ring

/-- Lemma 24 [lem:trace]. The event depends on `X` only and serves all solutions; the norm on the
right includes the cell area `h²`. -/
theorem lem_trace (A : ℝ) (hA : 20 < A) : ∃ B₁ : ℝ, ∀ B : ℝ, B₁ ≤ B → ∃ CB u₀ : ℝ,
    ∀ (u M d : ℝ) (N : ℕ) [NeZero N], TracePar B u₀ u M d N →
    ∃ G : Set (Site N → ℝ), MeasurableSet G ∧
      stdGauss (Site N) Gᶜ ≤ ENNReal.ofReal (Real.exp (-u ^ 2)) ∧
      ∀ X ∈ G, ∀ (W : Site N → Site N → ℂ) (v : Site N → ℂ), SymmSol A u M d X W v →
        ‖W 0 0‖ ≤ u ^ CB * Real.sqrt (((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖W x x‖ ^ 2) +
          Real.exp (-(A * u)) := by
  obtain ⟨Cg, hCg, hgood⟩ := goodField_prob
  obtain ⟨ℓ₁, hℓ₁, hloc⟩ := localize
  obtain ⟨C₁, Bl, hC₁, hloc⟩ := hloc A hA
  obtain ⟨cA, Bg, hcA, hgram⟩ := gramGood_prob A hA
  obtain ⟨ℓR, hℓR, hret⟩ := return_le
  set C₀ := max Cg C₁ with hC₀
  obtain ⟨CR, BR, hCR, hret⟩ := hret C₀
  obtain ⟨Bd, hdiag⟩ := trace_diag_ge hA hcA C₀ ℓ₁
  refine ⟨max (max Bl Bg) (max (max BR Bd) 1), fun B hB => ?_⟩
  simp only [max_le_iff] at hB
  obtain ⟨⟨hBl, hBg⟩, ⟨hBR, hBd⟩, hB1⟩ := hB
  obtain ⟨u₁, hloc⟩ := hloc B hBl
  obtain ⟨u₂, hgram⟩ := hgram B hBg
  obtain ⟨u₃, hret⟩ := hret B hBR
  obtain ⟨u₄, hdiag⟩ := hdiag B hBd
  refine ⟨7 * (12 * B) + 2 * ℓR + 1,
    max (max (max u₁ u₂) (max u₃ u₄)) (max 2 (6 * Real.exp 3 * CR ^ 2)), fun u M d N _ hT => ?_⟩
  have hle := hT.large
  simp only [max_le_iff] at hle
  obtain ⟨⟨⟨hu1, hu2⟩, hu3, hu4⟩, h2, hCu⟩ := hle
  have hT' : ∀ v, v ≤ u → TracePar B v u M d N := fun v hv => { hT with large := hv }
  obtain ⟨hK, hKu, hKN2, hM, hεl, hε, hN13, -⟩ := trace_par hB1 h2 hT
  have hu0 : 0 < u := by linarith
  have hK0 : 0 < parK u B := by linarith
  have hN8 : (8 : ℝ) ≤ N := by nlinarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : Real.log N ≤ 13 * u := by
    have h3 := Real.log_le_log (by positivity) hN13
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h3
    linarith
  set μ := stdGauss (Site N)
  set bad : Set (Site N → ℝ) :=
    {X | ¬ GoodField (Cg * u ^ 2) X} ∪ {X | ¬ GramGood cA A B u X} with hbad
  refine ⟨(toMeasurable μ bad)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add (hgood N u (by linarith) hlog)
      (hgram u M d N (hT' _ hu2))).trans ?_)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 2 ≤ Real.exp (2 * u ^ 2) := by
      have := Real.add_one_le_exp (2 * u ^ 2)
      nlinarith
    have h4 : Real.exp (-u ^ 2) = Real.exp (2 * u ^ 2) * Real.exp (-(3 * u ^ 2)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h4]
    nlinarith [Real.exp_pos (-(3 * u ^ 2))]
  · intro X hX W v hS
    have hXb : X ∉ bad := fun h => hX (subset_toMeasurable _ _ h)
    rw [hbad, Set.mem_union, not_or] at hXb
    have hXg : GoodField (C₀ * u ^ 2) X := trace_good_mono (by
      gcongr
      exact le_max_left _ _) (not_not.1 hXb.1)
    have hXG : GramGood cA A B u X := not_not.1 hXb.2
    obtain ⟨D, hD0, hD, hbig⟩ := hloc u M d N (hT' _ hu1) X W v hS
    have hT0 : 0 ≤ Real.sqrt (((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖W x x‖ ^ 2) := Real.sqrt_nonneg _
    have hCB : 0 ≤ u ^ (7 * (12 * B) + 2 * ℓR + 1) := Real.rpow_nonneg hu0.le _
    rcases lt_or_ge D (Real.exp (-((A + 30) * u))) with hsmall | hlarge
    · refine le_add_of_nonneg_of_le (mul_nonneg hCB hT0) (hD.trans ?_)
      have h3 : 6 ≤ Real.exp (17 * u) := by
        have := Real.add_one_le_exp (17 * u)
        linarith
      calc 6 * (N : ℝ) ^ 2 / parK u B * D ≤ 6 * (N : ℝ) ^ 2 * D := by
            gcongr
            exact div_le_self (by positivity) (by linarith)
        _ ≤ Real.exp (17 * u) * Real.exp (13 * u) * Real.exp (-((A + 30) * u)) := by gcongr
        _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
    · obtain ⟨w, a, hL, hw0, hw, ha⟩ := hbig hlarge
      have hL' : Loc A B u M d (C₀ * u ^ ℓ₁ / parK u B) X w a := trace_loc_mono (by
        have : 0 < u ^ ℓ₁ := Real.rpow_pos_of_pos hu0 _
        gcongr
        exact le_max_right _ _) hL
      have huR : 0 < u ^ ℓR := Real.rpow_pos_of_pos hu0 _
      have hε1 : parEps M N ≤ 1 := hε.trans (inv_le_one_of_one_le₀ (by nlinarith))
      have h3 := trace_undo (by linarith) hN8 (lt_of_lt_of_le (by positivity) hεl) hε1
        (by positivity : 0 ≤ CR * u ^ ℓR) hD0 hS
        (hret u M d N (hT' _ hu3) X hXg) hL' hw0 hw ha
        (hdiag u M d N (hT' _ hu4) X hXg hXG w a hL')
      refine le_add_of_le_of_nonneg (h3.trans ?_) (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_right ?_ hT0
      have h4 : parK u B ^ 7 = u ^ (7 * (12 * B)) := by
        rw [parK, ← Real.rpow_mul_natCast hu0.le]
        push_cast
        ring_nf
      have h5 : (u ^ ℓR) ^ 2 = u ^ (2 * ℓR) := by
        rw [← Real.rpow_mul_natCast hu0.le]
        push_cast
        ring_nf
      calc 6 * Real.exp 3 * (CR * u ^ ℓR) ^ 2 * parK u B ^ 7 =
            6 * Real.exp 3 * CR ^ 2 * (u ^ (7 * (12 * B)) * u ^ (2 * ℓR)) := by
            rw [mul_pow, h4, h5]
            ring
        _ ≤ u * (u ^ (7 * (12 * B)) * u ^ (2 * ℓR)) := by gcongr
        _ = _ := by
            rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_one]
            ring

end AndersonEdge.Chart
