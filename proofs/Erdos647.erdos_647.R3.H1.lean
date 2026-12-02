import OMAReductions.R_Erdos647_erdos_647_R3

open Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R3.H1 := by
  intro u L hp
  induction L generalizing u with
  | nil => simp
  | cons q L ih =>
    have hq : q.Prime := hp q (by simp)
    have htail : ∀ p ∈ L, p.Prime := fun p hmem => hp p (List.mem_cons_of_mem _ hmem)
    have hrec := ih (u * q) htail
    have hstep : (u * q).divisors.card ≤ 2 * u.divisors.card := by
      rcases eq_or_ne u 0 with rfl | hu
      · simp [Nat.divisors_zero]
      have hcover : (u * q).divisors ⊆
          (u.divisors ×ˢ q.divisors).image (fun t => t.1 * t.2) := by
        intro d hd
        obtain ⟨hdvd, _hne⟩ := Nat.mem_divisors.mp hd
        let a := Nat.gcd d u
        have ha_d : a ∣ d := Nat.gcd_dvd_left d u
        have ha_u : a ∣ u := Nat.gcd_dvd_right d u
        have ha0 : a ≠ 0 := Nat.gcd_ne_zero_right hu
        have hb_mul : d / a ∣ (u / a) * q := by
          have hmul : a * (d / a) ∣ a * ((u / a) * q) := by
            calc
              a * (d / a) = d := Nat.mul_div_cancel' ha_d
              _ ∣ u * q := hdvd
              _ = a * ((u / a) * q) := by
                rw [← Nat.mul_assoc, Nat.mul_div_cancel' ha_u]
          exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero ha0) hmul
        have hone : Nat.gcd (d / a) (u / a) = 1 := by
          have hgcd : a * Nat.gcd (d / a) (u / a) = a := by
            rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ha_d, Nat.mul_div_cancel' ha_u]
          have : a * Nat.gcd (d / a) (u / a) = a * 1 := by simpa using hgcd
          exact Nat.mul_left_cancel (Nat.pos_of_ne_zero ha0) this
        have hbq : d / a ∣ q :=
          (Nat.coprime_iff_gcd_eq_one.mpr hone).dvd_of_dvd_mul_right
            (by simpa [Nat.mul_comm] using hb_mul)
        refine mem_image.mpr ⟨(a, d / a), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Nat.mem_divisors.mpr ⟨ha_u, hu⟩
        · exact Nat.mem_divisors.mpr ⟨hbq, hq.ne_zero⟩
        · exact Nat.mul_div_cancel' ha_d
      have hqcard : q.divisors.card = 2 := by
        rw [hq.divisors]
        exact Finset.card_pair hq.ne_one.symm
      calc
        (u * q).divisors.card ≤
            ((u.divisors ×ˢ q.divisors).image (fun t => t.1 * t.2)).card :=
          card_le_card hcover
        _ ≤ (u.divisors ×ˢ q.divisors).card := card_image_le
        _ = u.divisors.card * q.divisors.card := card_product _ _
        _ = u.divisors.card * 2 := by rw [hqcard]
        _ = 2 * u.divisors.card := by ring
    calc
      (u * (q :: L).prod).divisors.card = ((u * q) * L.prod).divisors.card := by
        simp [List.prod_cons, Nat.mul_assoc]
      _ ≤ 2 ^ L.length * (u * q).divisors.card := hrec
      _ ≤ 2 ^ L.length * (2 * u.divisors.card) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (q :: L).length * u.divisors.card := by
        simp [List.length_cons, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
