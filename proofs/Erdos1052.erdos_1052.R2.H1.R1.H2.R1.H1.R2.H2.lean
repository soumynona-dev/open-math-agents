import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2
open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2.H2 := by
  intro P e
  let T := P.filter fun p => p % 3 = 2 ∧ Odd (e p)
  have h : ∀ p f, p % 3 = 2 → Odd f → 3 ∣ 1 + p ^ f := by
    rintro p f hp ⟨k, rfl⟩
    have : p ^ (2 * k + 1) % 3 = 2 := by rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    omega
  have nz : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by omega
  rw [← Nat.prime_three.pow_dvd_iff_le_factorization nz]
  calc 3 ^ T.card = ∏ _ ∈ T, 3 := (prod_const 3).symm
    _ ∣ ∏ p ∈ T, (1 + p ^ e p) := prod_dvd_prod_of_dvd _ _ fun p hp => by
      obtain ⟨_, a, b⟩ := mem_filter.mp hp; exact h p (e p) a b
    _ ∣ ∏ p ∈ P, (1 + p ^ e p) := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
