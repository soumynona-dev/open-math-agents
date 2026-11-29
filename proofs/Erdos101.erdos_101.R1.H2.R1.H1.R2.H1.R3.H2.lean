import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3
import Mathlib

/-! No five collinear points, so each vertical line meets the set in at most four points. -/

open scoped Classical
open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3.H2 := by
  intro S hfree
  have hfib : ∀ x : ℝ, (S.filter fun p => p 0 = x).card ≤ 4 := by
    intro x
    by_contra hgt
    have h5 : 5 ≤ (S.filter fun p => p 0 = x).card := by omega
    obtain ⟨T, hTs, hTcard⟩ := exists_subset_card_eq h5
    have hTset : ↑T ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro p hp
      exact (mem_filter.mp (hTs hp)).1
    have hsame : ∀ p ∈ T, p 0 = x := by
      intro p hp
      exact (mem_filter.mp (hTs hp)).2
    have hcol : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
      obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < T.card)
      rw [collinear_iff_of_mem (show p0 ∈ (T : Set (EuclideanSpace ℝ (Fin 2))) from hp0)]
      let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      refine ⟨v, ?_⟩
      intro p hp
      refine ⟨p 1 - p0 1, ?_⟩
      ext i
      fin_cases i
      · simp [v, hsame p hp, hsame p0 hp0]
      · simp [v, sub_add_cancel]
    have hncard : (T : Set (EuclideanSpace ℝ (Fin 2))).ncard = 5 := by
      simp [hTcard]
    exact hfree (T : Set (EuclideanSpace ℝ (Fin 2))) hTset T.finite_toSet hncard hcol
  let slice : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun p => (S.filter fun q => q 0 = p 0).image fun q => (p, q)
  have hsrc : (S ×ˢ S).filter (fun v => v.1 0 = v.2 0) = S.biUnion slice := by
    ext v
    constructor
    · intro hv
      have hv' := mem_filter.mp hv
      have hvS := mem_product.mp hv'.1
      refine mem_biUnion.mpr ⟨v.1, hvS.1, ?_⟩
      simp only [slice]
      exact mem_image.mpr ⟨v.2, mem_filter.mpr ⟨hvS.2, hv'.2.symm⟩, rfl⟩
    · intro hv
      obtain ⟨p, hp, hv2⟩ := mem_biUnion.mp hv
      simp only [slice] at hv2
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hv2
      obtain ⟨hqS, hq0⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hqS⟩, hq0.symm⟩
  have hdisj : Set.PairwiseDisjoint (S : Set _) slice := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [slice, mem_image] at hv1 hv2
    obtain ⟨q1, _, rfl⟩ := hv1
    obtain ⟨q2, _, hpair⟩ := hv2
    exact hpq (congrArg Prod.fst hpair.symm)
  have hsum : ((S ×ˢ S).filter fun v => v.1 0 = v.2 0).card =
      ∑ p ∈ S, (S.filter fun q => q 0 = p 0).card := by
    rw [hsrc, card_biUnion hdisj]
    refine sum_congr rfl fun p hp => ?_
    simp only [slice]
    rw [card_image_of_injective]
    intro q1 q2 hq
    exact congrArg Prod.snd hq
  have hle : ∑ p ∈ S, (S.filter fun q => q 0 = p 0).card ≤ 4 * S.card := by
    calc
      ∑ p ∈ S, (S.filter fun q => q 0 = p 0).card ≤ ∑ p ∈ S, 4 :=
        sum_le_sum fun p hp => hfib (p 0)
      _ = S.card * 4 := by simp [sum_const]
      _ = 4 * S.card := Nat.mul_comm _ _
  simpa [hsum] using hle
