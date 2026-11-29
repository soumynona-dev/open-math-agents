import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3
import Mathlib

/-! A quadratic cap forces the subset to be a strict quarter of the set. -/

open scoped Classical
open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3.H1 := by
  intro C T B hT hsub hsq
  rw [Nat.pow_two] at hsq
  have ht : 0 < T.card := by omega
  have hinter : B ∩ T = B := inter_eq_left.mpr hsub
  have hdiff : (T \ B).card = T.card - B.card := by
    rw [card_sdiff, hinter]
  have h4 : 4 * B.card < T.card := by
    by_contra hge
    have hle : T.card ≤ 4 * B.card := Nat.le_of_not_gt hge
    have hsqT : T.card * T.card ≤ (4 * B.card) * (4 * B.card) := Nat.mul_le_mul hle hle
    have h16 : (4 * B.card) * (4 * B.card) = 16 * (B.card * B.card) := by ring
    have hleft : 16 * (B.card * B.card) ≤ 16 * (C * T.card) :=
      Nat.mul_le_mul_left 16 hsq
    have hC : 16 * C < T.card := by omega
    have hright : 16 * (C * T.card) < T.card * T.card := by
      calc
        16 * (C * T.card) = (16 * C) * T.card := by ring
        _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right hC ht
    omega
  refine ⟨h4, ?_⟩
  rw [hdiff]
  omega
