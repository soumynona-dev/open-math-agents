import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1
import Mathlib

/-! A base-p carry contributes at least one to the Legendre quotient difference. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1.H1 := by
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
  rw [hdiff]
  split_ifs with hcarry
  · rw [Nat.le_div_iff_mul_le hpj_pos, one_mul]
    exact hcarry
  · exact Nat.zero_le _
