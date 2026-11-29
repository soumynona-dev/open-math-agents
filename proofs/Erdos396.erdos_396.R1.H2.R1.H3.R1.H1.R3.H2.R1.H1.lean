import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1
import Mathlib

/-! A prefix of carry indices is a subset of the carry set, so its length is a lower bound. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H2_R1.H1 := by
  intro p n L hp hn hdvd hpref
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact Nat.zero_le _
  have hsub : Ico 1 (L + 1) ⊆
      (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [mem_Ico] at hj
    exact hpref j hj.1 (Nat.lt_succ_iff.mp hj.2)
  calc
    L = (Ico 1 (L + 1)).card := by
      rw [Nat.card_Ico]
      omega
    _ ≤ ((Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      card_le_card hsub
