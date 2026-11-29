import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2
import Mathlib

/-! Pairs that meet an exceptional set or the diagonal are at most (2|B| + 1)|S|. -/

open scoped Classical
open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro S B hB
  let P := S ×ˢ S
  let A := P.filter fun v => v.1 ∈ B
  let C := P.filter fun v => v.2 ∈ B
  let D := P.filter fun v => v.1 = v.2
  have hsub : P.filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2) ⊆ A ∪ C ∪ D := by
    intro v hv
    obtain ⟨hvP, hvOr⟩ := mem_filter.mp hv
    rcases hvOr with h1 | h2 | h3
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hvP, h1⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hvP, h2⟩))))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hvP, h3⟩))
  have hA : A = B ×ˢ S := by
    ext v
    simp only [A, P, mem_filter, mem_product]
    constructor
    · intro h
      exact ⟨h.2, h.1.2⟩
    · intro h
      exact ⟨⟨hB h.1, h.2⟩, h.1⟩
  have hC : C = S ×ˢ B := by
    ext v
    simp only [C, P, mem_filter, mem_product]
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, hB h.2⟩, h.2⟩
  have hD : D = S.image fun p => (p, p) := by
    ext v
    simp only [D, P, mem_filter, mem_product, mem_image]
    constructor
    · intro h
      refine ⟨v.1, h.1.1, ?_⟩
      ext <;> simp [h.2]
    · intro h
      obtain ⟨p, hp, rfl⟩ := h
      exact ⟨⟨hp, hp⟩, rfl⟩
  have hAc : A.card = B.card * S.card := by
    rw [hA, card_product]
  have hCc : C.card = S.card * B.card := by
    rw [hC, card_product]
  have hinj : Function.Injective (fun p : EuclideanSpace ℝ (Fin 2) => (p, p)) := by
    intro x y hxy
    exact congrArg Prod.fst hxy
  have hDc : D.card = S.card := by
    rw [hD, card_image_of_injective _ hinj]
  have hunion : (A ∪ C ∪ D).card ≤ A.card + C.card + D.card := by
    calc
      (A ∪ C ∪ D).card ≤ (A ∪ C).card + D.card := card_union_le _ _
      _ ≤ A.card + C.card + D.card := Nat.add_le_add_right (card_union_le _ _) _
  have hle : (P.filter (fun v => v.1 ∈ B ∨ v.2 ∈ B ∨ v.1 = v.2)).card ≤
      A.card + C.card + D.card :=
    le_trans (card_le_card hsub) hunion
  rw [hAc, hCc, hDc] at hle
  have hsum : B.card * S.card + S.card * B.card + S.card = (2 * B.card + 1) * S.card := by
    have hcomm : S.card * B.card = B.card * S.card := Nat.mul_comm _ _
    rw [hcomm, Nat.two_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [hsum] at hle
  exact hle
