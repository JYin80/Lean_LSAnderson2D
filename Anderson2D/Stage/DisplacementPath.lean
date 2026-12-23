module

public import Anderson2D.Stage.DisplacementDrift
public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# The barrier of the displacement line

The barrier `1/8 + e^{−u}/8 + .01` of §14.4 of Proposition 8 [wa:prop] on every stage and the
induction over the stages, from the integrated form of (14.10) [wa:displacement], the claim at the
nodes, the start and the joins.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The recursion on a stage -/

section Recursion

variable {n : ℕ}

/-- The integrated form of (14.10) [wa:displacement] on the nodes `a ≤ i ≤ e` of a run of states
`D`: for `a ≤ e₁ ≤ e₂ ≤ e` and `1 ≤ j ≤ n₀`,
`V_j(e₂) ≤ V_j(e₁) + ∑_{e₁≤i<e₂} τ_i(−(j + 100)V_j(i) + jV_{j+1}(i)) + η`, with `V_j(i)` at the
length factor `R_i` of (14.1) [wa:caps]. -/
def displacement_Rec (𝔟 s₀ η : ℝ) (n₀ : ℕ) (g : GridNodes n) (D : ℕ → RespData l) (a e : ℕ) :
    Prop :=
  ∀ e₁ e₂, a ≤ e₁ → e₁ ≤ e₂ → e₂ ≤ e → ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x,
    displacementDrift_V (capLen 𝔟 s₀ (gridTime g e₂)) j (D e₂) x ≤
      displacementDrift_V (capLen 𝔟 s₀ (gridTime g e₁)) j (D e₁) x +
        (∑ i ∈ Finset.Ico e₁ e₂, (gridTime g (i + 1) - gridTime g i) *
          (-((j : ℝ) + 100) * displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) j (D i) x +
            j * displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (j + 1) (D i) x)) + η

end Recursion

/-! ### The barrier on a stage -/

/-- The barrier `1/8 + e^{−u}/8 + .01` of §14.4 of Proposition 8 [wa:prop] on the nodes of a run,
for real functions `V j i x`: from the start line at ratio `1/5 + 1/100`, the integrated form of
(14.10) [wa:displacement] and, at every earlier node, the claim and the bound of `V_{n₀+1}`. -/
private theorem displacement_barrier {S : Type*} (t : ℕ → ℝ) (V : ℕ → ℕ → S → ℝ) {a e n₀ : ℕ}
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

/-- §14.4 of Proposition 8 [wa:prop]: the barrier `1/8 + e^{−u}/8 + .01` on every stage and the
induction over the stages give (14.10) [wa:displacement] at every node, from the integrated
recursion on a stage, the claim at the nodes with the bound of `V_{n₀+1}`, the start and the
joins. -/
theorem displacement_path {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (N : ℕ)
    (Start : Set (GridSpace (Site l) n Ωs)) (T : ℕ → Set (GridSpace (Site l) n Ωs))
    (Jn : RespData l → RespData l → Matrix (Site l) (Site l) ℝ → ℝ → Prop)
    (Prov : RespData l → ℝ → RespData l → ℝ → Prop) (L₀ s₀ sw K₀ η : ℝ) (n₀ : ℕ)
    (hdiv : IsStageDiv g L₀ s₀ sw N k) (hL₀ : 2000 * Real.log 16 ≤ L₀) (hn₀ : 1 ≤ n₀)
    (hK₀ : 1 ≤ K₀) (hη0 : 0 ≤ η) (hη : η * (100 * ((n₀ : ℝ) + 100)) ≤ 1)
    (hmesh : g.mesh * (1000 * ((n₀ : ℝ) + 1) ^ 402) ≤ η)
    (hrec : ∀ (ω : GridSpace (Site l) n Ωs) (r e : ℕ), r < N → ω ∈ T r → k r ≤ e →
      e ≤ k (r + 1) →
      let D := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r
      (∀ i, k r ≤ i → i < e → Prov (D (k r)) (gridTime g (k r)) (D i) (gridTime g i)) →
      displacement_Rec 𝔟 s₀ η n₀ g D (k r) e)
    (hnode : ∀ (ω : GridSpace (Site l) n Ωs) (r i : ℕ), r < N → k r ≤ i → i < k (r + 1) →
      let D := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r
      let R := capLen 𝔟 s₀ (gridTime g i)
      Prov (D (k r)) (gridTime g (k r)) (D i) (gridTime g i) →
      (∀ x, displacementDrift_V R 1 (D i) x ≤ K₀) →
        (∀ x, displacementDrift_V R n₀ (D i) x ≤ 1 / 32 * ((n₀ : ℝ) ^ 2 * K₀)) ∧
        ∀ x, displacementDrift_V R (n₀ + 1) (D i) x ≤ ((n₀ : ℝ) + 1) ^ 400 * K₀)
    (hstart : ∀ (ω : GridSpace (Site l) n Ωs) (dF : RespData l) (sF : ℝ),
      Prov dF sF (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (gridTime g (k 0)) →
      DisplLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (capLen 𝔟 s₀ (gridTime g (k 0))) K₀ n₀ (1 / 5))
    (hjoin : ∀ (ω : GridSpace (Site l) n Ωs) (r : ℕ) (dF : RespData l) (sF : ℝ), r ≤ N →
      sF ≤ gridTime g (k r) →
      Prov dF sF (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (gridTime g (k r)) →
      Jn (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (ℰ r ω)
        (gridTime g (k r)) →
      DisplLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀ (1 / 5) →
      DisplLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100)) :
    StepPathE E 𝔪 𝔟 ρ m g ℰ k N Start T Jn Prov
      (fun _ _ d s => DisplLine d (capLen 𝔟 s₀ s) K₀ n₀ 1)
      (fun _ _ d s => DisplLine d (capLen 𝔟 s₀ s) K₀ n₀ (1 / 5)) := by
  have hk : StrictMono k := hdiv.1
  -- the state of the run of a stage inside the stage, and the last join
  have hrun : ∀ (ω : GridSpace (Site l) n Ωs) (r i : ℕ), k r ≤ i → i < k (r + 1) →
      stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    fun ω r i h1 h2 => stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i h1 h2
  have hfz : ∀ r i, k r ≤ i → i < k (r + 1) → lastJoin k i = r := by
    intro r i h1 h2
    refine (Nat.findGreatest_eq_iff).2 ⟨(hk.id_le r).trans h1, fun _ => h1, fun q hq _ => ?_⟩
    exact not_le.2 (h2.trans_le (hk.monotone (Nat.succ_le_of_lt hq)))
  -- the barrier on one stage
  have stage : ∀ (ω : GridSpace (Site l) n Ωs) (r : ℕ), r < N → ω ∈ T r →
      DisplLine (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100) →
      ∀ e, k r ≤ e → e ≤ k (r + 1) →
      (∀ i, k r ≤ i → i < e → Prov (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)) (gridTime g (k r))
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) (gridTime g i)) →
      ∀ j : ℕ, 1 ≤ j → j ≤ n₀ → ∀ x,
        displacementDrift_V (capLen 𝔟 s₀ (gridTime g e)) j
            (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r e) x ≤
          (1 / 8 + Real.exp (-(gridTime g e - gridTime g (k r))) / 8 + 1 / 100 + 3 * η) *
            ((j : ℝ) ^ 2 * K₀) := by
    intro ω r hr hT hline e hke heN hProv
    have hwin := hrec ω r e hr hT hke heN hProv
    refine displacement_barrier (fun i => gridTime g i)
      (fun j i x => displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) j
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x)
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
      DisplLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100) →
      (∀ i, k r ≤ i → i < k (r + 1) → Prov (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (gridTime g (k r))
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) →
      DisplLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) (capLen 𝔟 s₀ (gridTime g (k (r + 1)))) K₀ n₀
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
  have join : ∀ (ω : GridSpace (Site l) n Ωs) (r : ℕ), r ≤ N → (∀ r' < r, ω ∈ T r') →
      (∀ q ≤ r, Jn (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω q) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k q)) (ℰ q ω)
        (gridTime g (k q))) →
      (∀ i', k 0 ≤ i' → i' < k r →
        Prov (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i') (gridTime g i')) →
      (∀ q ≤ r, Prov (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k (k q - 1))))
        (gridTime g (k (lastJoin k (k q - 1)))) (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω q)
          (gridTime g (k q))) →
      DisplLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀
        (1 / 5 + 1 / 100) := by
    intro ω r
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
      exact hjoin ω 0 _ _ (Nat.zero_le N) le_rfl hP (hJ 0 le_rfl) (hstart ω _ _ hP)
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
  intro ω j hjN _ hT hJ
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
    change DisplLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (capLen 𝔟 s₀ (gridTime g i)) K₀ n₀ 1
    have hPN' : ∀ i', k 0 ≤ i' → i' < i →
        Prov (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i') (gridTime g i') := hPN
    have hjoinr : DisplLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r))
        (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀ (1 / 5 + 1 / 100) :=
      join ω r (hrj.trans hjN) (fun q hq => hT q (by omega)) (fun q hq => hJ q (hq.trans hrj))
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
    change DisplLine (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1))
      (capLen 𝔟 s₀ (gridTime g (k (r + 1)))) K₀ n₀ (1 / 5)
    have hPN' : ∀ i', k 0 ≤ i' → i' < k (r + 1) →
        Prov (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k (lastJoin k i'))) (gridTime g (k (lastJoin k i')))
          (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i') (gridTime g i') := hPN
    have hjoinr : DisplLine (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r))
        (capLen 𝔟 s₀ (gridTime g (k r))) K₀ n₀ (1 / 5 + 1 / 100) :=
      join ω r hrN.le (fun p hp => hT p (by omega)) (fun p hp => hJ p (by omega))
        (fun i' h1 h2 => hPN' i' h1 (h2.trans hkr)) (fun p hp => hPJ p (Nat.lt_succ_of_le hp))
    exact hend ω r hrN (hT r hrj) hjoinr (fun i h1 h2 => by
      have h3 := hPN' i ((hk.monotone (Nat.zero_le r)).trans h1) h2
      rwa [hfz r i h1 h2] at h3)

end Anderson2D.Stage
