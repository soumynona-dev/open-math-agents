import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

/-! Complementary cardinality of a subset of an initial range. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H1 := by
  intro T m E hsub hlt
  have hinter : E ∩ range T = E := inter_eq_left.mpr hsub
  have hle : E.card ≤ T := by
    simpa [card_range] using card_le_card hsub
  have hcard : (range T \ E).card = T - E.card := by
    rw [card_sdiff, card_range, hinter]
  have hsum : E.card + (T - E.card) = T := Nat.add_sub_of_le hle
  omega
