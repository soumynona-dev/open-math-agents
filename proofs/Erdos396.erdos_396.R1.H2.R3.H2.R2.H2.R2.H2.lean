import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2
import Mathlib

/-! Doubling in base p produces a carry of 0 or 1, equal to the filtered indicator. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2.H2 := by
  intro p n hp
  rw [card_filter]
  refine sum_le_sum fun j _ => ?_
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hdivn : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  have h2n : 2 * n = 2 * (n % p ^ j) + (2 * (n / p ^ j)) * p ^ j := by
    have hstep : 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by
      congr 1
      exact hdivn.symm
    calc
      2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := hstep
      _ = 2 * (p ^ j * (n / p ^ j)) + 2 * (n % p ^ j) := by rw [Nat.mul_add]
      _ = 2 * ((n / p ^ j) * p ^ j) + 2 * (n % p ^ j) := by rw [Nat.mul_comm (p ^ j)]
      _ = (2 * (n / p ^ j)) * p ^ j + 2 * (n % p ^ j) := by rw [Nat.mul_assoc]
      _ = 2 * (n % p ^ j) + (2 * (n / p ^ j)) * p ^ j := by rw [Nat.add_comm]
  have hquot : (2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j + 2 * (n / p ^ j) := by
    rw [h2n]
    exact Nat.add_mul_div_right _ _ hpj_pos
  have hdiff : (2 * n) / p ^ j - 2 * (n / p ^ j) = (2 * (n % p ^ j)) / p ^ j := by
    rw [hquot, Nat.add_sub_cancel]
  have hmod_lt : n % p ^ j < p ^ j := Nat.mod_lt n hpj_pos
  have hle1 : (2 * (n % p ^ j)) / p ^ j ≤ 1 := by
    have : 2 * (n % p ^ j) < p ^ j * 2 := by
      rw [Nat.mul_comm]
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul this)
  rw [hdiff]
  split_ifs with hcarry
  · exact hle1
  · have : (2 * (n % p ^ j)) / p ^ j = 0 := Nat.div_eq_of_lt (by omega)
    simp [this]
