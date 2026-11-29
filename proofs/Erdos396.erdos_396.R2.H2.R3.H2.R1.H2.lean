import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

/-! A higher-scale Kummer carry forces a square bound and a strict Legendre jump. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H2 := by
  intro n p j hp hj hrem
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hmod_lt : n % p ^ j < p ^ j := Nat.mod_lt n hpj_pos
  have hsq : p ^ 2 ≤ 2 * n := by
    have hpj_ge : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
    have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
    exact le_trans hpj_ge (le_trans hrem (Nat.mul_le_mul_left 2 hmod_le))
  refine ⟨hsq, ?_⟩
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
  have hge : 1 ≤ (2 * (n % p ^ j)) / p ^ j := by
    rw [Nat.le_div_iff_mul_le hpj_pos, one_mul]
    exact hrem
  omega
