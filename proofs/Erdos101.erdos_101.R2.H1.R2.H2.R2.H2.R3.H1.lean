import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3
import Mathlib

/-! A finite plane set has a shear that separates points. -/

open scoped Classical
open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3.H1 := by
  intro S
  let pairs := (S ×ˢ S).filter fun v => v.1 ≠ v.2 ∧ v.1 1 ≠ v.2 1
  let bad : Finset ℝ := pairs.image fun v => (v.2 0 - v.1 0) / (v.1 1 - v.2 1)
  have hlt : bad.card < ENat.card ℝ := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _
  obtain ⟨t, ht⟩ := bad.exists_not_mem_of_card_lt_enatCard hlt
  refine ⟨t, ?_⟩
  intro p hp q hq hpq hproj
  by_cases hy : p 1 = q 1
  · have hx : p 0 = q 0 := by
      have hproj' : p 0 + t * p 1 = q 0 + t * p 1 := by simpa [hy] using hproj
      linear_combination hproj'
    have : p = q := by
      ext i
      fin_cases i
      · simpa using hx
      · simpa using hy
    exact hpq this
  · have hpair : (p, q) ∈ pairs := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, ⟨hpq, hy⟩⟩
    have hden : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
    have hslope : t = (q 0 - p 0) / (p 1 - q 1) := by
      have hmul : t * (p 1 - q 1) = q 0 - p 0 := by
        linear_combination hproj
      field_simp [hden] at hmul ⊢
      linarith
    have : t ∈ bad := by
      refine mem_image.mpr ⟨(p, q), hpair, ?_⟩
      simpa using hslope.symm
    exact ht this
