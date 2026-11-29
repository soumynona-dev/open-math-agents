import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3
import Mathlib

/-! Four disjoint dense pieces force the density to be at most one quarter. -/

open scoped Classical
open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3.H2 := by
  intro ρ _ S W0 W1 W2 W3 hS h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 r0 r1 r2 r3
  have h01c : (W0 ∪ W1).card = W0.card + W1.card := card_union_of_disjoint d01
  have d012 : Disjoint (W0 ∪ W1) W2 := disjoint_union_left.mpr ⟨d02, d12⟩
  have h012c : (W0 ∪ W1 ∪ W2).card = (W0 ∪ W1).card + W2.card :=
    card_union_of_disjoint d012
  have d0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
  have h0123c : (W0 ∪ W1 ∪ W2 ∪ W3).card = (W0 ∪ W1 ∪ W2).card + W3.card :=
    card_union_of_disjoint d0123
  have hsub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S := by
    intro x hx
    simp only [mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact h0 hx
    · exact h1 hx
    · exact h2 hx
    · exact h3 hx
  have hsum : W0.card + W1.card + W2.card + W3.card ≤ S.card := by
    have heq : W0.card + W1.card + W2.card + W3.card = (W0 ∪ W1 ∪ W2 ∪ W3).card := by
      rw [h0123c, h012c, h01c]
    rw [heq]
    exact card_le_card hsub
  refine ⟨hsum, ?_⟩
  have hsumR : (W0.card + W1.card + W2.card + W3.card : ℝ) ≤ S.card := by
    exact_mod_cast hsum
  have h4 : (4 : ℝ) * ρ * (S.card : ℝ) ≤
      (W0.card : ℝ) + (W1.card : ℝ) + (W2.card : ℝ) + (W3.card : ℝ) := by
    linarith
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hmul : ((4 : ℝ) * ρ) * (S.card : ℝ) ≤ (1 : ℝ) * (S.card : ℝ) := by
    calc
      ((4 : ℝ) * ρ) * (S.card : ℝ) ≤
          (W0.card : ℝ) + (W1.card : ℝ) + (W2.card : ℝ) + (W3.card : ℝ) := h4
      _ ≤ (S.card : ℝ) := hsumR
      _ = (1 : ℝ) * (S.card : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hpos
