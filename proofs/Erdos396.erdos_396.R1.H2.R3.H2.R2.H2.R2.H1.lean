import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2
import Mathlib

/-! If p^L divides n + 1, the first L base-p places are carries inside the log window. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2.H1 := by
  intro p n L hp hn hdvd
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · exact Nat.zero_le _
  have hpL_le : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hpow : p ^ L ≤ 2 * n := by omega
  have hLlog : L ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpow
  have hsub : Icc 1 L ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjL : j ≤ L := hj.2
    have hj_dvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
    obtain ⟨q, hq⟩ := hj_dvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
      have hq' : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos]
        rw [Nat.mul_add, Nat.mul_one]
      have hsum : n + 1 = p ^ j * (q - 1) + p ^ j := by
        rw [hq, hq']
      have hsub : n = p ^ j * (q - 1) + p ^ j - 1 := by omega
      have hassoc : p ^ j * (q - 1) + p ^ j - 1 = p ^ j * (q - 1) + (p ^ j - 1) := by
        exact Nat.add_sub_assoc (by
          have : 0 < p ^ j := pow_pos hp.pos j
          omega) _
      rw [hsub, hassoc, Nat.add_comm]
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        have : 0 < p ^ j := pow_pos hp.pos j
        omega)
    rw [mem_filter, mem_Icc]
    refine ⟨⟨hj1, hjL.trans hLlog⟩, ?_⟩
    rw [hmod]
    have hpj_ge2 : 2 ≤ p ^ j := by
      have hp1 : p ≤ p ^ j := by
        simpa [Nat.pow_one] using (Nat.pow_le_pow_right hp.pos hj1 : p ^ 1 ≤ p ^ j)
      exact le_trans hp.two_le hp1
    omega
  calc
    L = (Icc 1 L).card := by
      rw [Nat.card_Icc]
      omega
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      card_le_card hsub
