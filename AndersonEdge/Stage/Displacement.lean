module

public import AndersonEdge.Stage.DisplacementNode
public import AndersonEdge.Stage.DisplacementStart
public import AndersonEdge.Stage.DisplacementTests

/-!
# The displacement line over a frame (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- The barrier `1/8 + e^{−u}/8 + .01` for the finite system of displacement inequalities of §18.2
[inw:12.2] on the nodes of a stage, for real functions `V j i x`: from the start line at ratio
`1/5 + 1/100`, the integrated inequalities and, at every earlier node, the claim and the bound of
`V_{n₀+1}`. -/
theorem displacement_barrier {S : Type*} (t : ℕ → ℝ) (V : ℕ → ℕ → S → ℝ) {a e n₀ : ℕ}
    {K₀ η U W : ℝ} (hn₀ : 1 ≤ n₀) (hK₀ : 1 ≤ K₀) (hη0 : 0 ≤ η)
    (hη : η * (100 * ((n₀ : ℝ) + 100)) ≤ 1) (hUW : ((n₀ : ℝ) + 1) * U ≤ W)
    (hW : (n₀ : ℝ) + 1 ≤ W) (ht : ∀ i, t i ≤ t (i + 1))
    (hτ : ∀ i, (t (i + 1) - t i) * (1000 * W) ≤ η)
    (hline : ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x, V j a x ≤ (1 / 5 + 1 / 100) * (j : ℝ) ^ 2 * K₀)
    (hwin : ∀ e₁ e₂, a ≤ e₁ → e₁ ≤ e₂ → e₂ ≤ e → ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x,
      V j e₂ x ≤ V j e₁ x + (∑ i ∈ Finset.Ico e₁ e₂, (t (i + 1) - t i) *
        (-((j : ℝ) + 100) * V j i x + j * V (j + 1) i x)) + η)
    (hnode : ∀ i, a ≤ i → i < e → (∀ x, V 1 i x ≤ K₀) →
      (∀ x, V n₀ i x ≤ 1 / 32 * ((n₀ : ℝ) ^ 2 * K₀)) ∧ ∀ x, V (n₀ + 1) i x ≤ U * K₀) :
    ∀ e', a ≤ e' → e' ≤ e → ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x,
      V j e' x ≤ (1 / 8 + Real.exp (-(t e' - t a)) / 8 + 1 / 100 + 3 * η) * ((j : ℝ) ^ 2 * K₀) := by
  have hn₀r : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hmono : Monotone t := monotone_nat_of_le_succ ht
  have hηs : η ≤ 1 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_left
      (show (10000 : ℝ) ≤ 100 * ((n₀ : ℝ) + 100) by linarith) hη0
    linarith
  have hηn : η * n₀ ≤ 1 / 100 := by
    have h1 := mul_le_mul_of_nonneg_left
      (show 100 * (n₀ : ℝ) ≤ 100 * ((n₀ : ℝ) + 100) by linarith) hη0
    linarith
  have hτ0 : ∀ i, 0 ≤ t (i + 1) - t i := fun i => sub_nonneg.2 (ht i)
  intro e'
  induction e' using Nat.strong_induction_on with
  | _ e ih =>
    intro hae hee j hj hjn x
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hjn' : (j : ℝ) ≤ n₀ := by exact_mod_cast hjn
    have hw : 1 ≤ (j : ℝ) ^ 2 * K₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hjr) hK₀
    have hw0 : 0 ≤ (j : ℝ) ^ 2 * K₀ := zero_le_one.trans hw
    have hex : ∀ i, a ≤ i → Real.exp (-(t i - t a)) ≤ 1 := fun i hi =>
      Real.exp_le_one_iff.2 (neg_nonpos.2 (sub_nonneg.2 (hmono hi)))
    have hstep1 : ∀ i, (t (i + 1) - t i) * ((j : ℝ) + 100) ≤ 1 := fun i => by
      have h2 : (j : ℝ) + 100 ≤ 1000 * W := by linarith
      exact (mul_le_mul_of_nonneg_left h2 (hτ0 i)).trans ((hτ i).trans (by linarith))
    have hstart : ∀ y, ∀ q : ℕ, 1 ≤ q → q ≤ n₀ →
        V q a y ≤ (1 / 8 + Real.exp (-(t a - t a)) / 8 + 1 / 100 + η) * ((q : ℝ) ^ 2 * K₀) := by
      intro y q hq hqn
      refine (hline q hq hqn y).trans ?_
      rw [mul_assoc (1 / 5 + 1 / 100 : ℝ), sub_self, neg_zero, Real.exp_zero]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (sq_nonneg _) (by linarith))
    rcases eq_or_lt_of_le hae with h | h
    · subst h
      exact (hstart x j hj hjn).trans (mul_le_mul_of_nonneg_right (by linarith) hw0)
    have hprev : ∀ i, a ≤ i → i < e → ∀ q : ℕ, 1 ≤ q → q ≤ n₀ → ∀ y,
        V q i y ≤ (1 / 8 + Real.exp (-(t i - t a)) / 8 + 1 / 100 + 3 * η) *
          ((q : ℝ) ^ 2 * K₀) := fun i hi hie => ih i hie hi (hie.le.trans hee)
    have hV1 : ∀ i, a ≤ i → i < e → ∀ y, V 1 i y ≤ K₀ := fun i hi hie y => by
      refine (hprev i hi hie 1 le_rfl hn₀ y).trans ?_
      rw [Nat.cast_one, one_pow, one_mul]
      exact mul_le_of_le_one_left (by linarith) (by linarith [hex i hi])
    rcases eq_or_lt_of_le hjn with hj0 | hjlt
    · -- the top order `j = n₀`, from the node line one step before
      obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
      have hke : a ≤ e₀ := by omega
      have h1 := hwin e₀ (e₀ + 1) hke (Nat.le_succ _) hee j hj hjn x
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
      obtain ⟨hVn, hVn1⟩ := hnode e₀ hke (Nat.lt_of_succ_le hee) (hV1 e₀ hke (Nat.lt_succ_self _))
      have hVn' : V j e₀ x ≤ 1 / 32 * ((j : ℝ) ^ 2 * K₀) := by
        rw [hj0]
        exact hVn x
      have hVn1' : V (j + 1) e₀ x ≤ U * K₀ := by
        rw [hj0]
        exact hVn1 x
      have c1 := hstep1 e₀
      have c2 : (t (e₀ + 1) - t e₀) * (j : ℝ) * U ≤ η / 1000 := by
        have hU0 : (j : ℝ) * U ≤ W := by
          rcases le_or_gt 0 U with hU | hU
          · exact (mul_le_mul_of_nonneg_right (by linarith) hU).trans hUW
          · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hU.le).trans (by linarith)
        have h3 := mul_le_mul_of_nonneg_left hU0 (hτ0 e₀)
        have h4 := hτ e₀
        rw [mul_assoc]
        linarith
      have a1 : V j e₀ x * (1 - (t (e₀ + 1) - t e₀) * ((j : ℝ) + 100)) ≤
          1 / 32 * ((j : ℝ) ^ 2 * K₀) * (1 - (t (e₀ + 1) - t e₀) * ((j : ℝ) + 100)) :=
        mul_le_mul_of_nonneg_right hVn' (sub_nonneg.2 c1)
      have a2 : 1 / 32 * ((j : ℝ) ^ 2 * K₀) * (1 - (t (e₀ + 1) - t e₀) * ((j : ℝ) + 100)) ≤
          1 / 32 * ((j : ℝ) ^ 2 * K₀) :=
        mul_le_of_le_one_right (mul_nonneg (by norm_num) hw0)
          (by linarith [mul_nonneg (hτ0 e₀) (show (0 : ℝ) ≤ (j : ℝ) + 100 by linarith)])
      have a3 : (t (e₀ + 1) - t e₀) * (j : ℝ) * V (j + 1) e₀ x ≤ η / 1000 * K₀ := by
        refine (mul_le_mul_of_nonneg_left hVn1'
          (mul_nonneg (hτ0 e₀) (Nat.cast_nonneg j))).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right c2 (by linarith)
      have a4 : η / 1000 * K₀ ≤ η * ((j : ℝ) ^ 2 * K₀) := by
        have h2 : K₀ ≤ (j : ℝ) ^ 2 * K₀ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hjr)
        exact mul_le_mul (by linarith) h2 (by linarith) hη0
      have a5 : η ≤ η * ((j : ℝ) ^ 2 * K₀) := le_mul_of_one_le_right hη0 hw
      have a6 : 1 / 32 * ((j : ℝ) ^ 2 * K₀) + η * ((j : ℝ) ^ 2 * K₀) +
          η * ((j : ℝ) ^ 2 * K₀) ≤
          (1 / 8 + Real.exp (-(t (e₀ + 1) - t a)) / 8 + 1 / 100 + 3 * η) *
            ((j : ℝ) ^ 2 * K₀) := by
        rw [← add_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right
          (by linarith [Real.exp_pos (-(t (e₀ + 1) - t a))]) hw0
      have e1 : V j e₀ x + (t (e₀ + 1) - t e₀) *
            (-((j : ℝ) + 100) * V j e₀ x + j * V (j + 1) e₀ x) + η =
          V j e₀ x * (1 - (t (e₀ + 1) - t e₀) * ((j : ℝ) + 100)) +
            (t (e₀ + 1) - t e₀) * j * V (j + 1) e₀ x + η := by ring
      linarith
    · -- `j < n₀`, from the last node below the barrier
      classical
      obtain ⟨s, hks, hQV, hse, hgt⟩ : ∃ s, a ≤ s ∧
          V j s x ≤ (1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + η) * ((j : ℝ) ^ 2 * K₀) ∧
          s ≤ e ∧ ∀ i, s < i → i ≤ e → a ≤ i →
            (1 / 8 + Real.exp (-(t i - t a)) / 8 + 1 / 100 + η) * ((j : ℝ) ^ 2 * K₀) < V j i x := by
        let Q : ℕ → Prop := fun s => a ≤ s ∧
          V j s x ≤ (1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + η) * ((j : ℝ) ^ 2 * K₀)
        have hQ0 : Q a := ⟨le_rfl, hstart x j hj hjn⟩
        have hQs : Q (Nat.findGreatest Q e) := Nat.findGreatest_spec hae hQ0
        refine ⟨_, hQs.1, hQs.2, Nat.findGreatest_le e, fun i h1 h2 h3 => ?_⟩
        by_contra hc
        exact Nat.findGreatest_is_greatest h1 h2 ⟨h3, not_lt.1 hc⟩
      rcases eq_or_lt_of_le hse with hs | hs
      · rw [hs] at hQV
        exact hQV.trans (mul_le_mul_of_nonneg_right (by linarith) hw0)
      have hj1 : j + 1 ≤ n₀ := hjlt
      have h1 := hwin s e hks hs.le hee j hj hjn x
      rw [Finset.sum_eq_sum_Ico_succ_bot hs] at h1
      have hVj1 : ∀ i, a ≤ i → i < e → V (j + 1) i x ≤
          (1 / 8 + Real.exp (-(t i - t a)) / 8 + 1 / 100 + 3 * η) *
            (((j : ℝ) + 1) ^ 2 * K₀) := fun i hi hie => by
        have h2 := hprev i hi hie (j + 1) (by omega) hj1 x
        rwa [Nat.cast_add, Nat.cast_one] at h2
      have alg : ∀ c : ℝ, 135 / 1000 ≤ c →
          -((j : ℝ) + 100) * ((c + η) * ((j : ℝ) ^ 2 * K₀)) +
            (j : ℝ) * ((c + 3 * η) * (((j : ℝ) + 1) ^ 2 * K₀)) ≤
              -(13 * ((j : ℝ) ^ 2 * K₀)) := by
        intro c hc
        have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := le_self_pow₀ hjr two_ne_zero
        have hηj : η * (j : ℝ) ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hjn' hη0).trans hηn
        have b1 : c * (j : ℝ) ≤ c * (j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hj2 (by linarith)
        have b2 : 135 / 1000 * (j : ℝ) ^ 2 ≤ c * (j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        have b3 : η * (j : ℝ) * (j : ℝ) ^ 2 ≤ 1 / 100 * (j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hηj (sq_nonneg _)
        have b4 : η * (j : ℝ) ≤ η * (j : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hj2 hη0
        have b5 : 0 ≤ η * (j : ℝ) ^ 2 := mul_nonneg hη0 (sq_nonneg _)
        have b6 : c * (-98 * (j : ℝ) ^ 2 + j) +
            η * (2 * (j : ℝ) ^ 3 - 94 * (j : ℝ) ^ 2 + 3 * j) ≤ -(13 * (j : ℝ) ^ 2) := by
          have e3 : η * (2 * (j : ℝ) ^ 3 - 94 * (j : ℝ) ^ 2 + 3 * j) =
              2 * (η * j * j ^ 2) - 94 * (η * j ^ 2) + 3 * (η * j) := by ring
          have e4 : c * (-98 * (j : ℝ) ^ 2 + j) = -98 * (c * j ^ 2) + c * j := by ring
          have b7 := sq_nonneg (j : ℝ)
          linarith
        have e5 : -((j : ℝ) + 100) * ((c + η) * ((j : ℝ) ^ 2 * K₀)) +
            (j : ℝ) * ((c + 3 * η) * (((j : ℝ) + 1) ^ 2 * K₀)) =
            (c * (-98 * (j : ℝ) ^ 2 + j) +
              η * (2 * (j : ℝ) ^ 3 - 94 * (j : ℝ) ^ 2 + 3 * j)) * K₀ := by ring
        rw [e5, show -(13 * ((j : ℝ) ^ 2 * K₀)) = -(13 * (j : ℝ) ^ 2) * K₀ by ring]
        exact mul_le_mul_of_nonneg_right b6 (by linarith)
      have hbar : ∀ i, (135 : ℝ) / 1000 ≤ 1 / 8 + Real.exp (-(t i - t a)) / 8 + 1 / 100 :=
        fun i => by linarith [Real.exp_pos (-(t i - t a))]
      -- the first node of the window
      have hfirst : V j s x + (t (s + 1) - t s) *
            (-((j : ℝ) + 100) * V j s x + j * V (j + 1) s x) ≤
          (1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + η) * ((j : ℝ) ^ 2 * K₀) := by
        have c1 := hstep1 s
        have a1 : V j s x * (1 - (t (s + 1) - t s) * ((j : ℝ) + 100)) ≤
            (1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + η) * ((j : ℝ) ^ 2 * K₀) *
              (1 - (t (s + 1) - t s) * ((j : ℝ) + 100)) :=
          mul_le_mul_of_nonneg_right hQV (sub_nonneg.2 c1)
        have a2 : (t (s + 1) - t s) * j * V (j + 1) s x ≤ (t (s + 1) - t s) * j *
            ((1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + 3 * η) *
              (((j : ℝ) + 1) ^ 2 * K₀)) :=
          mul_le_mul_of_nonneg_left (hVj1 s hks hs) (mul_nonneg (hτ0 s) (Nat.cast_nonneg j))
        have a3 : (t (s + 1) - t s) * (-((j : ℝ) + 100) *
              ((1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + η) * ((j : ℝ) ^ 2 * K₀)) +
            (j : ℝ) * ((1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + 3 * η) *
              (((j : ℝ) + 1) ^ 2 * K₀))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hτ0 s) ((alg _ (hbar s)).trans (by linarith))
        have e1 : V j s x + (t (s + 1) - t s) *
              (-((j : ℝ) + 100) * V j s x + j * V (j + 1) s x) =
            V j s x * (1 - (t (s + 1) - t s) * ((j : ℝ) + 100)) +
              (t (s + 1) - t s) * j * V (j + 1) s x := by ring
        have e2 : ∀ c d q τ : ℝ, c * (1 - τ * q) + τ * j * d = c + τ * (-q * c + j * d) :=
          fun c d q τ => by ring
        have e3 := e2 ((1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + η) * ((j : ℝ) ^ 2 * K₀))
          ((1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + 3 * η) * (((j : ℝ) + 1) ^ 2 * K₀))
          ((j : ℝ) + 100) (t (s + 1) - t s)
        linarith
      -- the later nodes of the window lie above the barrier
      have hrest : ∑ i ∈ Finset.Ico (s + 1) e, (t (i + 1) - t i) *
            (-((j : ℝ) + 100) * V j i x + j * V (j + 1) i x) ≤
          -(13 * ((j : ℝ) ^ 2 * K₀)) * (t e - t (s + 1)) := by
        rw [← stb_tele t (Nat.succ_le_of_lt hs), Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
        have hki : a ≤ i := by omega
        rw [mul_comm (-(13 * ((j : ℝ) ^ 2 * K₀)))]
        refine mul_le_mul_of_nonneg_left ?_ (hτ0 i)
        have hX := (hgt i (by omega) hi2.le hki).le
        have hY := mul_le_mul_of_nonneg_left (hVj1 i hki hi2) (Nat.cast_nonneg (α := ℝ) j)
        have hX' := mul_le_mul_of_nonpos_left hX (show -((j : ℝ) + 100) ≤ 0 by linarith)
        exact (add_le_add hX' hY).trans (alg _ (hbar i))
      -- the barrier decreases by at most one eighth per unit of time
      have hlip : Real.exp (-(t s - t a)) ≤ Real.exp (-(t e - t a)) + (t e - t s) := by
        have hd : 0 ≤ t e - t s := sub_nonneg.2 (hmono hs.le)
        have h2 : Real.exp (-(t e - t a)) =
            Real.exp (-(t s - t a)) * Real.exp (-(t e - t s)) := by
          rw [← Real.exp_add]
          ring_nf
        have h3 := Real.add_one_le_exp (-(t e - t s))
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(t s - t a))).le
        have h5 := mul_le_mul_of_nonneg_right (hex s hks) hd
        rw [h2]
        linarith
      have hτs : t (s + 1) - t s ≤ η := by
        refine le_trans (le_mul_of_one_le_right (hτ0 s) ?_) (hτ s)
        linarith
      have hd1 : 0 ≤ t e - t (s + 1) := sub_nonneg.2 (hmono (Nat.succ_le_of_lt hs))
      have a5 : η ≤ η * ((j : ℝ) ^ 2 * K₀) := le_mul_of_one_le_right hη0 hw
      have a6 : (1 / 8 + Real.exp (-(t s - t a)) / 8 + 1 / 100 + η -
            13 * (t e - t (s + 1))) * ((j : ℝ) ^ 2 * K₀) ≤
          (1 / 8 + Real.exp (-(t e - t a)) / 8 + 1 / 100 + 2 * η) * ((j : ℝ) ^ 2 * K₀) :=
        mul_le_mul_of_nonneg_right (by linarith) hw0
      linarith

/-- The induction over the stages in §18.2 [inw:12.2]: the integrated inequalities on a stage, the
claim at the nodes with the bound of `V_{n₀+1}`, the start line on the start event and the joins
give the displacement line at every node, and at ratio `1/5` before every join. -/
theorem displacement_path {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (N : ℕ)
    (Start : Set (GridSpace (Site l) n Ωs)) (T : ℕ → Set (GridSpace (Site l) n Ωs))
    (Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop)
    (Prov : RespData l → ℝ → RespData l → ℝ → Prop) (L₀ s₀ sw K₀ η : ℝ) (n₀ : ℕ)
    (hdiv : IsStageDiv g L₀ s₀ sw N k) (hL₀ : 2000 * Real.log 16 ≤ L₀) (hn₀ : 1 ≤ n₀)
    (hK₀ : 1 ≤ K₀) (hη0 : 0 ≤ η) (hη : η * (100 * ((n₀ : ℝ) + 100)) ≤ 1)
    (hmesh : g.mesh * (1000 * ((n₀ : ℝ) + 1) ^ 402) ≤ η)
    (hrec : ∀ (ω : GridSpace (Site l) n Ωs) (r e : ℕ), r < N → ω ∈ T r → k r ≤ e →
      e ≤ k (r + 1) →
      let D := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      (∀ i, k r ≤ i → i < e → Prov (D (k r)) (gridTime g (k r)) (D i) (gridTime g i)) →
      displacement_Rec 𝔟 s₀ η n₀ g D (k r) e)
    (hnode : ∀ (ω : GridSpace (Site l) n Ωs) (r i : ℕ), r < N → k r ≤ i → i < k (r + 1) →
      let D := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      let R := capLen 𝔟 s₀ (gridTime g i)
      Prov (D (k r)) (gridTime g (k r)) (D i) (gridTime g i) →
      (∀ x, displacementDrift_V R 1 (D i) x ≤ K₀) →
        (∀ x, displacementDrift_V R n₀ (D i) x ≤ 1 / 32 * ((n₀ : ℝ) ^ 2 * K₀)) ∧
        ∀ x, displacementDrift_V R (n₀ + 1) (D i) x ≤ ((n₀ : ℝ) + 1) ^ 400 * K₀)
    (hstart : ∀ ω ∈ Start, ∀ (dF : RespData l) (sF : ℝ),
      Prov dF sF (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) (gridTime g (k 0)) →
      DisplLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) (capLen 𝔟 s₀ (gridTime g (k 0))) K₀ n₀ (1 / 5))
    (hjoin : ∀ (ω : GridSpace (Site l) n Ωs) (r : ℕ) (dF : RespData l) (sF : ℝ), r ≤ N →
      sF ≤ gridTime g (k r) →
      Prov dF sF (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (gridTime g (k r)) →
      Jn (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (ℰ r ω)
        (gridTime g (k r)) →
      DisplLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀ (1 / 5) →
      DisplLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100)) :
    StepPathE E 𝔪 γ 𝔟 ρ m g ℰ k N Start T Jn Prov
      (fun _ _ d s => DisplLine d (capLen 𝔟 s₀ s) K₀ n₀ 1)
      (fun _ _ d s => DisplLine d (capLen 𝔟 s₀ s) K₀ n₀ (1 / 5)) := by
  have hk : StrictMono k := hdiv.1
  -- the state of the run of a stage inside the stage, and the last join
  have hrun : ∀ (ω : GridSpace (Site l) n Ωs) (r i : ℕ), k r ≤ i → i < k (r + 1) →
      stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i :=
    fun ω r i h1 h2 => stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i h1 h2
  have hfz : ∀ r i, k r ≤ i → i < k (r + 1) → lastJoin k i = r := by
    intro r i h1 h2
    refine (Nat.findGreatest_eq_iff).2 ⟨(hk.id_le r).trans h1, fun _ => h1, fun q hq _ => ?_⟩
    exact not_le.2 (h2.trans_le (hk.monotone (Nat.succ_le_of_lt hq)))
  -- the barrier on one stage
  have stage : ∀ (ω : GridSpace (Site l) n Ωs) (r : ℕ), r < N → ω ∈ T r →
      DisplLine (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100) →
      ∀ e, k r ≤ e → e ≤ k (r + 1) →
      (∀ i, k r ≤ i → i < e → Prov (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)) (gridTime g (k r))
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) (gridTime g i)) →
      ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x,
        displacementDrift_V (capLen 𝔟 s₀ (gridTime g e)) j
            (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r e) x ≤
          (1 / 8 + Real.exp (-(gridTime g e - gridTime g (k r))) / 8 + 1 / 100 + 3 * η) *
            ((j : ℝ) ^ 2 * K₀) := by
    intro ω r hr hT hline e hke heN hProv
    have hwin := hrec ω r e hr hT hke heN hProv
    refine displacement_barrier (fun i => gridTime g i)
      (fun j i x => displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) j
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) x)
      (U := ((n₀ : ℝ) + 1) ^ 400) (W := ((n₀ : ℝ) + 1) ^ 402) hn₀ hK₀ hη0 hη ?_ ?_
      (fun i => stb_time_mono g (Nat.le_succ i))
      (fun i => (mul_le_mul_of_nonneg_right (stb_step_le_mesh g i)
        (by positivity)).trans hmesh)
      (fun j hj hjn x => hline j hj hjn x) (fun e₁ e₂ h1 h2 h3 => hwin e₁ e₂ h1 h2 h3)
      (fun i hi hie hV1 => hnode ω r i hr hi (hie.trans_le heN) (hProv i hi hie) hV1) e hke
      le_rfl
    · rw [← pow_succ']
      exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
    · exact le_self_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
  -- the end of a stage
  have htail : ∀ r < N, Real.exp (-(gridTime g (k (r + 1)) - gridTime g (k r))) ≤ 1 / 16 := by
    intro r hr
    have h1 := (hdiv.2.2.2.2 r hr).1
    have h16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    calc Real.exp (-(gridTime g (k (r + 1)) - gridTime g (k r))) ≤ Real.exp (-Real.log 16) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / 16 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hηs : η ≤ 1 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_left
      (show (10000 : ℝ) ≤ 100 * ((n₀ : ℝ) + 100) by
        have : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
        linarith) hη0
    linarith
  have hend : ∀ (ω : GridSpace (Site l) n Ωs) (r : ℕ), r < N → ω ∈ T r →
      DisplLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100) →
      (∀ i, k r ≤ i → i < k (r + 1) → Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (gridTime g (k r))
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)) →
      DisplLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)) (capLen 𝔟 s₀ (gridTime g (k (r + 1)))) K₀ n₀
        (1 / 5) := by
    intro ω r hr hT hline hP j hj hjn x
    have hkr : k r < k (r + 1) := hk (Nat.lt_succ_self r)
    have h0 := hrun ω r (k r) le_rfl hkr
    have h1 := stage ω r hr hT (by rw [h0]; exact hline) (k (r + 1)) hkr.le le_rfl
      (fun i hi1 hi2 => by rw [h0, hrun ω r i hi1 hi2]; exact hP i hi1 hi2) j hj hjn x
    rw [stageRunDataE_eq_pre] at h1
    refine h1.trans ?_
    rw [mul_assoc (1 / 5 : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith [htail r hr])
      (mul_nonneg (sq_nonneg _) (by linarith))
  -- the induction over the stages
  have join : ∀ (ω : GridSpace (Site l) n Ωs) (r : ℕ), ω ∈ Start → r ≤ N →
      (∀ r' < r, ω ∈ T r') →
      (∀ q ≤ r, Jn (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω q) (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k q)) (ℰ q ω)
        (gridTime g (k q))) →
      (∀ i', k 0 ≤ i' → i' < k r →
        Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      (∀ q ≤ r, Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k (k q - 1))))
        (gridTime g (k (lastJoin k (k q - 1)))) (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω q)
          (gridTime g (k q))) →
      DisplLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100) := by
    intro ω r hω
    induction r with
    | zero =>
      intro _ _ hJ _ hPJ
      have h0 : lastJoin k (k 0 - 1) = 0 := by
        refine (Nat.findGreatest_eq_iff).2
          ⟨Nat.zero_le _, fun h => absurd rfl h, fun q hq hq' => ?_⟩
        have := hk hq
        omega
      have hP := hPJ 0 le_rfl
      rw [h0] at hP
      exact hjoin ω 0 _ _ (Nat.zero_le N) le_rfl hP (hJ 0 le_rfl) (hstart ω hω _ _ hP)
    | succ r ih =>
      intro hr hT hJ hPN hPJ
      have hrN : r < N := Nat.lt_of_succ_le hr
      have hkr : k r < k (r + 1) := hk (Nat.lt_succ_self r)
      have hline := ih hrN.le (fun q hq => hT q (hq.trans (Nat.lt_succ_self r)))
        (fun q hq => hJ q (hq.trans (Nat.le_succ r)))
        (fun i' h1 h2 => hPN i' h1 (h2.trans hkr)) (fun q hq => hPJ q (hq.trans (Nat.le_succ r)))
      have hpre := hend ω r hrN (hT r (Nat.lt_succ_self r)) hline (fun i h1 h2 => by
        have h3 := hPN i ((hk.monotone (Nat.zero_le r)).trans h1) h2
        rwa [hfz r i h1 h2] at h3)
      have hlj : lastJoin k (k (r + 1) - 1) = r := hfz r _ (by omega) (by omega)
      have hP := hPJ (r + 1) le_rfl
      rw [hlj] at hP
      exact hjoin ω (r + 1) _ _ hr (stb_time_mono g hkr.le) hP (hJ (r + 1) le_rfl) hpre
  intro ω j hjN hω hT hJ
  refine ⟨fun i hi0 hij hPN hPJ => ?_, fun q hq1 hqj hPN hPJ => ?_⟩
  · -- the node line
    obtain ⟨r, hr⟩ : ∃ r, lastJoin k i = r := ⟨_, rfl⟩
    have hkri : k r ≤ i := by
      rw [← hr]
      exact Nat.findGreatest_spec (P := fun q => k q ≤ i) (Nat.zero_le i) hi0
    have hir : i < k (r + 1) := by
      by_contra hc
      rw [not_lt] at hc
      have h1 : r + 1 ≤ i := (hk.id_le (r + 1)).trans hc
      exact Nat.findGreatest_is_greatest (P := fun q => k q ≤ i) (k := r + 1) (n := i)
        (by change lastJoin k i < r + 1; omega) h1 hc
    have hrj : r ≤ j + 1 := hk.le_iff_le.1 (hkri.trans hij)
    change DisplLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (capLen 𝔟 s₀ (gridTime g i)) K₀ n₀ 1
    have hPN' : ∀ i', k 0 ≤ i' → i' < i →
        Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i') (gridTime g i') := hPN
    have hjoinr : DisplLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r))
        (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀ (1 / 5 + 1 / 100) :=
      join ω r hω (hrj.trans hjN) (fun q hq => hT q (by omega)) (fun q hq => hJ q (hq.trans hrj))
        (fun i' h1 h2 => hPN' i' h1 (h2.trans_le hkri))
        (fun q hq => hPJ q ((hk.monotone hq).trans hkri))
    intro q hq hqn x
    have hw0 : 0 ≤ (q : ℝ) ^ 2 * K₀ := mul_nonneg (sq_nonneg _) (by linarith)
    rw [mul_assoc (1 : ℝ)]
    rcases eq_or_lt_of_le hrj with hreq | hrlt
    · have hik : i = k r := le_antisymm (by rw [hreq]; exact hij) hkri
      rw [hik]
      refine (hjoinr q hq hqn x).trans ?_
      rw [mul_assoc (1 / 5 + 1 / 100 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) hw0
    · have hrN : r < N := by omega
      have hkr : k r < k (r + 1) := hk (Nat.lt_succ_self r)
      have h0 := hrun ω r (k r) le_rfl hkr
      have h1 := stage ω r hrN (hT r (by omega)) (by rw [h0]; exact hjoinr) i hkri hir.le
        (fun i' hi1 hi2 => by
          rw [h0, hrun ω r i' hi1 (hi2.trans hir)]
          have h3 := hPN' i' ((hk.monotone (Nat.zero_le r)).trans hi1) hi2
          rwa [hfz r i' hi1 (hi2.trans hir)] at h3) q hq hqn x
      rw [hrun ω r i hkri hir] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hw0)
      have : Real.exp (-(gridTime g i - gridTime g (k r))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (sub_nonneg.2 (stb_time_mono g hkri)))
      linarith
  · -- the join line
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hrj : r ≤ j := Nat.succ_le_succ_iff.1 hqj
    have hrN : r < N := hrj.trans_lt hjN
    have hkr : k r < k (r + 1) := hk (Nat.lt_succ_self r)
    change DisplLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1))
      (capLen 𝔟 s₀ (gridTime g (k (r + 1)))) K₀ n₀ (1 / 5)
    have hPN' : ∀ i', k 0 ≤ i' → i' < k (r + 1) →
        Prov (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i') (gridTime g i') := hPN
    have hjoinr : DisplLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r))
        (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀ (1 / 5 + 1 / 100) :=
      join ω r hω hrN.le (fun p hp => hT p (by omega)) (fun p hp => hJ p (by omega))
        (fun i' h1 h2 => hPN' i' h1 (h2.trans hkr)) (fun p hp => hPJ p (Nat.lt_succ_of_le hp))
    exact hend ω r hrN (hT r hrj) hjoinr (fun i h1 h2 => by
      have h3 := hPN' i ((hk.monotone (Nat.zero_le r)).trans h1) h2
      rwa [hfz r i h1 h2] at h3)

end

/-! ### The premises over a frame -/

/-- `𝔪^{1/A_b} ≤ 𝔟` from `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem displacement_root {𝔪 𝔟 Ab : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (hAb : 1 ≤ Ab)
    (h : 𝔪 ≤ 𝔟 ^ Ab) : 𝔪 ^ Ab⁻¹ ≤ 𝔟 := by
  have hA : 0 < Ab := by linarith
  calc 𝔪 ^ Ab⁻¹ ≤ (𝔟 ^ Ab) ^ Ab⁻¹ := Real.rpow_le_rpow h𝔪.le h (by positivity)
    _ = 𝔟 := by rw [← Real.rpow_mul h𝔟.le, mul_inv_cancel₀ hA.ne', Real.rpow_one]

/-- The mass and the width of the state of the run at the node `i` are `K = 𝔪/Y` and
`β = Y²γe^{−s}` at its time. -/
private theorem displacement_run_scale {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i : ℕ) :
    (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m = 𝔪 / m.im ∧
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  constructor <;> simp only [stageRunDataE, baseData]

/-- The mass and the width of the state before the join `r` are `K = 𝔪/Y` and `β = Y²γe^{−s}` at
the time of the join. -/
private theorem displacement_pre_scale {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ) :
    (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).m = 𝔪 / m.im ∧
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).β = m.im ^ 2 * remVar γ (gridTime g (k r)) := by
  constructor <;> simp only [stagePreE, stagePreOfE, baseData]

/-- The premises of `displacement_path` over a frame with the record `UnitFrame.OK`
(§18.2 [inw:12.2]): `n₀, K₀` come after `A_b` and before the later constants, and
`η = 1/(100(n₀ + 100))`. The integrated inequality holds on the tests, the claim at the nodes comes
from `displacement_node`, the start line from the slope bound on the start event, and the join line
from the weighted join bound. -/
private theorem displacement_premises (U : UnitFrame) (c₀ C₀ cf Cf cg Csp : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hcf : 0 < cf) (hCf : 0 < Cf) (hCsp : 0 < Csp) (hU : U.OK c₀ C₀ cf Cf cg Csp)
    (t2 : Tier2) (ht2 : t2.OK) (Ab : ℝ) (hAb : 1 ≤ Ab) :
    ∃ (n₀ : ℕ) (K₀ : ℝ), 1 ≤ n₀ ∧ 1 ≤ K₀ ∧ ∀ t4 : Tier4, t4.OK → t4.n₀ = n₀ → t4.K₀ = K₀ →
    ∀ (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK →
    ∀ L₀ : ℝ, t6.L₀s ≤ L₀ → ∀ t8 : Tier8, t8.OK 0 1 (dExp / 400) →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let s₀ := dExp * Real.log 𝔟
    let Λ := Real.log 𝔪
    let η := 1 / (100 * ((n₀ : ℝ) + 100))
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs),
    StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc) T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
    ∀ A B : ℝ → ℝ,
      CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
    let c : Ctx :=
      ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
    let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
    let Prov := ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ (d₀.β / d₀.m) m
    IsStageDiv g L₀ s₀ (60 * Λ) N k ∧ g.mesh * (1000 * ((n₀ : ℝ) + 1) ^ 402) ≤ η ∧
    (∀ (ω : GridSpace (Site l) n Ωs) (r e : ℕ), r < N → ω ∈ T ℰ r → k r ≤ e → e ≤ k (r + 1) →
      let D := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      (∀ i, k r ≤ i → i < e → Prov (D (k r)) (gridTime g (k r)) (D i) (gridTime g i)) →
      displacement_Rec 𝔟 s₀ η n₀ g D (k r) e) ∧
    (∀ (ω : GridSpace (Site l) n Ωs) (r i : ℕ), r < N → k r ≤ i → i < k (r + 1) →
      let D := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      let R := capLen 𝔟 s₀ (gridTime g i)
      Prov (D (k r)) (gridTime g (k r)) (D i) (gridTime g i) →
      (∀ x, displacementDrift_V R 1 (D i) x ≤ K₀) →
        (∀ x, displacementDrift_V R n₀ (D i) x ≤ 1 / 32 * ((n₀ : ℝ) ^ 2 * K₀)) ∧
        ∀ x, displacementDrift_V R (n₀ + 1) (D i) x ≤ ((n₀ : ℝ) + 1) ^ 400 * K₀) ∧
    (∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 γ 𝔟 l E m n Ωs g (k 0) ↑Fam,
      ∀ (dF : RespData l) (sF : ℝ),
      Prov dF sF (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) (gridTime g (k 0)) →
      DisplLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) (capLen 𝔟 s₀ (gridTime g (k 0))) K₀ n₀
        (1 / 5)) ∧
    ∀ (ω : GridSpace (Site l) n Ωs) (r : ℕ) (dF : RespData l) (sF : ℝ), r ≤ N →
      sF ≤ gridTime g (k r) →
      Prov dF sF (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (gridTime g (k r)) →
      JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀ (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r)
        (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (ℰ r ω) (gridTime g (k r)) →
      DisplLine (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀ (1 / 5) →
      DisplLine (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100) := by
  have hCP : 0 < t2.CP := ht2.2.2.2.1.trans_le ht2.2.2.2.2
  obtain ⟨n₀, hn₀, K₀, η₁, 𝔪₁, hK₀, hη₁, hnode⟩ :=
    displacement_node c₀ C₀ cf Cf t2.CP Ab hc₀ hcf hCf hCP hAb
  refine ⟨n₀, K₀, hn₀, hK₀, fun t4 ht4 hn hK Mo B₀ DS aρ CF Cc h5 t6 ht6 L₀ hL₀ t8 h8 => ?_⟩
  obtain ⟨haS, haE, hbS, -, -, hτ, hδR, hζm, hζ1, -⟩ := id ht6
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (100 * ((n₀ : ℝ) + 100)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨Ag, 𝔪₂, hAg, htests⟩ := displacement_tests U c₀ C₀ cf Cf cg Csp hc₀ hC₀ hU t2 Ab hAb t4
    ht4 Mo B₀ DS aρ CF Cc h5 t6 ht6 L₀ hL₀ t8 h8 η hη0
  obtain ⟨hbase, hroot, hsymb, -, hdelta, -, hslope⟩ := hU
  obtain ⟨𝔪₃, h𝔪₃⟩ := hbase Ab
  obtain ⟨𝔪₄, h𝔪₄⟩ := hroot Ab
  obtain ⟨𝔪₅, h𝔪₅⟩ := hsymb Ab
  obtain ⟨𝔪₆, h𝔪₆⟩ := hdelta t8 h8.2.2.2.1 (one_pos.trans_le h8.2.2.1) (min η₁ (1 / 4))
    (lt_min hη₁ (by norm_num)) Ab
  obtain ⟨𝔪₇, h𝔪₇⟩ := displacementStart_start c₀ C₀ Ab B₀ Csp (K₀ / 5) n₀ hc₀ hC₀ hAb hCsp
    (by linarith)
  obtain ⟨𝔪₉, h𝔪₉⟩ := hslope Ab
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = t6.aEnd * kwExp / (1600 * Ab) := ⟨_, rfl⟩
  have hkw : 0 < kwExp := by norm_num [kwExp]
  have haE0 : 0 < t6.aEnd := haS.trans haE
  have hq0 : 0 < q := by rw [hq]; positivity
  obtain ⟨CJ, hCJ, hjn⟩ := displacement_join n₀ (2 ^ 800 * (1 + ((t6.δR * t6.ζm) ^ 800)⁻¹)) q
    t6.bS hq0 hbS
  have hev : ∀ᶠ 𝔪 : ℝ in atTop, 1 < 𝔪 ^ Ab⁻¹ ∧ CJ * (𝔪 ^ Ab⁻¹) ^ (-bjExp) ≤ 1 / 100 ∧
      1000 * ((n₀ : ℝ) + 1) ^ 402 / η ≤ 𝔪 ∧ 1 ≤ 𝔪 := by
    have h1 : Tendsto (fun 𝔪 : ℝ => 𝔪 ^ Ab⁻¹) atTop atTop := tendsto_rpow_atTop (by positivity)
    have h2 : Tendsto (fun 𝔪 : ℝ => CJ * (𝔪 ^ Ab⁻¹) ^ (-bjExp)) atTop (nhds (CJ * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num [bjExp] : 0 < bjExp)).comp h1).const_mul CJ
    rw [mul_zero] at h2
    filter_upwards [h1.eventually_gt_atTop 1,
      h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 100),
      eventually_ge_atTop (1000 * ((n₀ : ℝ) + 1) ^ 402 / η), eventually_ge_atTop 1]
      with 𝔪 a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨𝔪₈, h𝔪₈⟩ := eventually_atTop.1 hev
  refine ⟨Ag, max 𝔪₉ (max (max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄)) (max (max 𝔪₅ 𝔪₆) (max 𝔪₇ 𝔪₈))), ?_⟩
  intro 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam ρ s₀ Λ
  simp only [max_le_iff] at h𝔪
  obtain ⟨l9, ⟨⟨l1, l2⟩, l3, l4⟩, ⟨l5, l6⟩, l7, l8⟩ := h𝔪
  obtain ⟨⟨hγ, hγ𝔪, h𝔟, h𝔟2, h𝔪𝔟, -, hl63, hlB, hfree⟩, hmesh, hdiv⟩ :=
    h𝔪₃ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k l3 hfr
  obtain ⟨hcY, hYC, -⟩ := h𝔪₄ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k l4 hfr
  have hsym := h𝔪₅ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k l5 hfr
  obtain ⟨hΔ0, hΔ⟩ := h𝔪₆ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k l6 hfr
  obtain ⟨g1, g2, g3, g4⟩ := h𝔪₈ 𝔪 l8
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := hc₀.trans_le hcY
  have hb := displacement_root h𝔪0 h𝔟 hAb h𝔪𝔟
  have h𝔟1 : 1 < 𝔟 := g1.trans_le hb
  have hΔ1 : U.delta t8 𝔟 m.im ≤ 1 / 4 := hΔ.trans (min_le_right _ _)
  have hΔ2 : U.delta t8 𝔟 m.im < 1 := by linarith
  have hξ : 𝔟 ^ (-bjExp) ≤ (𝔪 ^ Ab⁻¹) ^ (-bjExp) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hb (by norm_num [bjExp])
  obtain ⟨T, hT, hTrec⟩ := htests 𝔪 γ 𝔟 l2 l E m n Ωs P g N k hfr Fam hFam
  rw [← hη]
  refine ⟨T, hT, fun ℰ hℰ A B hAB => ?_⟩
  intro c d₀ Prov
  have hs : ∀ j ω, (ℰ j ω).IsSymm := hℰ.1.1
  have hk : StrictMono k := hdiv.1
  have ht0 : gridTime g (k 0) = s₀ := hdiv.2.2.1
  have hRL : ∀ s, 1 ≤ capLen 𝔟 s₀ s := fun s => le_max_left _ _
  have hmono := fun {a b : ℕ} (h : a ≤ b) => stb_time_mono g h
  refine ⟨hdiv, ?_, fun ω r e hr hω h1 h2 h3 => ?_, fun ω r i hr h1 h2 h3 hV => ?_,
    fun ω hω dF sF h => ?_, fun ω r dF sF hr hsF h hJ hθ => ?_⟩
  · -- the mesh
    have h1 : g.mesh ≤ (𝔪 ^ 64)⁻¹ := by
      have hl1 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
        calc 𝔪 ^ 64 = 𝔪 ^ 63 * 𝔪 := pow_succ _ _
          _ ≤ γ * (l : ℝ) ^ 2 * 𝔪 := mul_le_mul_of_nonneg_right hl63 h𝔪0.le
          _ = γ * 𝔪 * (l : ℝ) ^ 2 := by ring
          _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hγ𝔪
      have hl2 : 1 ≤ (l : ℝ) ^ 2 := (one_le_pow₀ g4).trans hl1
      calc g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
        _ ≤ ((l : ℝ) ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl2 (by linarith)
        _ = ((l : ℝ) ^ 2)⁻¹ := Real.rpow_neg_one _
        _ ≤ _ := inv_anti₀ (by positivity) hl1
    have h2 : 1000 * ((n₀ : ℝ) + 1) ^ 402 ≤ η * 𝔪 ^ 64 := by
      rw [div_le_iff₀ hη0] at g3
      calc 1000 * ((n₀ : ℝ) + 1) ^ 402 ≤ 𝔪 * η := g3
        _ ≤ 𝔪 ^ 64 * η := mul_le_mul_of_nonneg_right (le_self_pow₀ g4 (by norm_num)) hη0.le
        _ = _ := mul_comm _ _
    calc g.mesh * (1000 * ((n₀ : ℝ) + 1) ^ 402) ≤ (𝔪 ^ 64)⁻¹ * (η * 𝔪 ^ 64) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = η := by field_simp
  · have := hTrec ℰ hℰ A B hAB ω r e hr hω h1 h2 h3
    rwa [hn] at this
  · -- the claim at a node
    obtain ⟨hord, -⟩ := h3
    have hRS := rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY0 h𝔟1 r i
      h1 h2.le (displacement_isSome hY0 hΔ2 hord.1)
    obtain ⟨hDm, hDβ⟩ := displacement_run_scale E 𝔪 γ 𝔟 ρ m g ℰ k ω r i
    have hi0 : s₀ ≤ gridTime g i := ht0 ▸ hmono ((hk.monotone (Nat.zero_le r)).trans h1)
    refine ⟨hnode 𝔪 γ 𝔟 l1 hγ hγ𝔪 h𝔟 h𝔟2 h𝔪𝔟 l E m hfree hcY hYC hsym (gridTime g i) _ _ _ _ _ _
      hRS hDm hDβ hi0 hΔ0 (hΔ.trans (min_le_left _ _)) hord _ (hRL _) hV, fun x => ?_⟩
    have := displacement_pow _ hRS (hRL _) hV (n₀ + 1) (Nat.le_add_left _ _) x
    push_cast at this
    exact this
  · -- the start
    obtain ⟨ho, -⟩ := h.1
    have hRS := rowBarrier_preRS (ρ := ρ) (ω := ω) hs hk hγ h𝔪0 hY0 h𝔟1 0
      (displacement_isSome hY0 hΔ2 ho)
    obtain ⟨hDm, hDβ⟩ := displacement_pre_scale E 𝔪 γ 𝔟 ρ m g ℰ k ω 0
    have hy := rowNode_y hY0 ho
    have hsl := h𝔪₉ B₀ DS aρ CF t2 t6 t8 L₀ Ag 𝔪 γ 𝔟 l E m n Ωs g N k ↑Fam ht2 l9 hfr ω hω ℰ
    rw [ht0] at hDβ ⊢
    intro j hj1 hj2 x
    refine (h𝔪₇ 𝔪 γ 𝔟 l7 hγ hγ𝔪 h𝔟 h𝔟2 h𝔪𝔟 l hl63 hlB m.im hcY hYC _ hRS hDm hDβ (fun x => ?_)
      hsl j hj1 hj2 x).trans ?_
    · have := abs_le.1 (hy x)
      constructor <;> linarith
    · have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hj1)
      nlinarith
  · -- the joins
    obtain ⟨hord, -, -, -, -, -, hrow, -⟩ := h
    have hsome := displacement_isSome hY0 hΔ2 hord.1
    have hRS := rowBarrier_preRS (ρ := ρ) (ω := ω) hs hk hγ h𝔪0 hY0 h𝔟1 r hsome
    obtain ⟨hJ1, -, -, hJ4⟩ := hJ
    have hpost := rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω r hsome hJ1
    have hRS' := rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω hs hk hγ h𝔪0 hY0 h𝔟1 r (k r) le_rfl
      (hk.monotone (Nat.le_succ r)) (by rw [hpost, Option.isSome_some])
    have hD := stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl
      (hk (Nat.lt_succ_self r))
    obtain ⟨hPm, hPβ⟩ := displacement_pre_scale E 𝔪 γ 𝔟 ρ m g ℰ k ω r
    obtain ⟨hDm, hDβ⟩ := displacement_run_scale E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)
    have hζ : t6.δR * t6.ζm ≤ t6.δR * zetaRamp t6.ζm sF (gridTime g (k r)) := by
      refine mul_le_mul_of_nonneg_left (le_min hζ1 (le_mul_of_one_le_right hζm.le ?_)) hδR.le
      exact Real.one_le_exp (by linarith)
    have hKW := displacement_moment hRS (one_pos.trans_le (hRL _))
      (mul_pos hδR hζm) hζ hτ.le hrow
    have hW := (hJ4 q hq0.le (le_of_eq hq)).1
    rw [← hD] at hW ⊢
    have h1 := hjn l _ _ _ _ _ hRS hRS' (hDm.trans hPm.symm) (hDβ.trans hPβ.symm) (hRL _)
      (hξ.trans (Real.rpow_le_one_of_one_le_of_nonpos g1.le (by norm_num [bjExp]))) hKW hW
      K₀ (1 / 5) hK₀ hθ
    intro j hj1 hj2 x
    refine (h1 j hj1 hj2 x).trans ?_
    have h2 : CJ * 𝔟 ^ (-bjExp) ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hξ hCJ.le).trans g2
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (by linarith)

/-- The displacement moments of §18.2 [inw:12.2]: over every frame with the record `UnitFrame.OK`
the displacement line holds along the stages, at ratio one at the nodes and `1/5` before the
joins. -/
theorem displacement_holds : FrameGen L3aUnit := by
  intro U c₀ C₀ cf Cf cg Csp hc₀ hC₀ hcf hCf _ hCsp hU t2 ht2 Ab hAb
  obtain ⟨n₀, K₀, hn₀, hK₀, h⟩ := displacement_premises U c₀ C₀ cf Cf cg Csp hc₀ hC₀ hcf hCf hCsp hU
    t2 ht2 Ab hAb
  refine ⟨n₀, K₀, hn₀, by linarith, fun t4 ht4 hn hK Mo B₀ DS aρ CF Cc h5 t6 ht6 => ?_⟩
  have hL16 : 2000 * Real.log 16 ≤ t6.L₀s := ht6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨0, fun L₀ hL₀ Cs jmax hCs _ => ⟨1, dExp / 400, one_pos, by norm_num [dExp],
    fun C ϑ h8 => ?_⟩⟩
  intro t8
  obtain ⟨Ag, 𝔪₀, h⟩ := h t4 ht4 hn hK Mo B₀ DS aρ CF Cc h5 t6 ht6 L₀ hL₀ t8 h8
  refine ⟨Ag, 𝔪₀, fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ Start
  obtain ⟨T, hT, h⟩ := h 𝔪 γ 𝔟 h𝔪 l E m n Ωs P g N k hfr Fam hFam
  refine ⟨T, hT, fun ℰ hℰ A B hAB => ?_⟩
  intro c d₀ c₀'
  obtain ⟨hdiv, hmesh, a1, a2, a3, a4⟩ := h ℰ hℰ A B hAB
  have hp := displacement_path E 𝔪 γ 𝔟 ρ m g ℰ k N Start (T ℰ) (JoinOK 𝔟 Ab t6.aEnd t6.bS A s₀)
    (ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀ c₀' m) L₀ s₀ (60 * Λ) K₀
    (1 / (100 * ((n₀ : ℝ) + 100))) n₀ hdiv (hL16.trans hL₀) hn₀ hK₀ (by positivity)
    (le_of_eq (by field_simp)) hmesh a1 a2 a3 a4
  rw [← hn, ← hK] at hp
  exact hp

end AndersonEdge
