import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

theorem PEqualNP.Outside.L_lib_3826 : (¬ (
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 12, 24, 25, 28, 35, 38, 39, 51, 54, 55, 57, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 6 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
    @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 3 rel = rel)) := by
  intro h
  dsimp only at h
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 12, 24, 25, 28, 35, 38, 39, 51, 54, 55, 57, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
  let px : Fin 6 → Bool := ![true, true, false, false, false, false]
  let q0 : Fin 6 → Bool := ![false, false, false, false, false, false]
  let q1 : Fin 6 → Bool := ![true, false, false, false, false, false]
  let q2 : Fin 6 → Bool := ![false, true, false, false, false, false]
  have hq0 : q0 ∈ rel := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    simp [q0, Fin.sum_univ_six]
  have hq1 : q1 ∈ rel := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    simp [q1, Fin.sum_univ_six]
  have hq2 : q2 ∈ rel := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    simp [q2, Fin.sum_univ_six]
  have hpx_not : px ∉ rel := by
    rw [Finset.mem_filter]; intro ⟨_, hx⟩
    simp [px, Fin.sum_univ_six] at hx
  let S : Finset (Fin 6 → Bool) := {q0, q1, q2}
  have hS_sub : S ⊆ rel := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  let c : (Fin 6 → Bool) → ZMod 3 := fun p => if p = q0 then 2 else (if p = q1 then 1 else (if p = q2 then 1 else (0)))
  have hne_0_1 : q0 ≠ q1 := by intro heq; exact absurd (congrFun heq 0) (by decide)
  have hne_0_2 : q0 ≠ q2 := by intro heq; exact absurd (congrFun heq 1) (by decide)
  have hne_1_2 : q1 ≠ q2 := by intro heq; exact absurd (congrFun heq 0) (by decide)
  have hc0 : c q0 = 2 := by simp [c]
  have hc1 : c q1 = 1 := by simp [c, hne_0_1.symm]
  have hc2 : c q2 = 1 := by simp [c, hne_0_2.symm, hne_1_2.symm]
  have hsum : (∑ p ∈ rel, c p) = 1 := by
    rw [← Finset.sum_subset hS_sub]
    · simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true, hne_0_1, hne_0_2, hne_1_2, hc0, hc1, hc2]
      decide
    · intro p _ hpS
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
      simp [c, hpS.1, hpS.2.1, hpS.2.2]
  have hcoord : ∀ i : Fin 6, (∑ p ∈ rel, c p * (if p i then (1 : ZMod 3) else 0)) = (if px i then (1 : ZMod 3) else 0) := by
    intro i
    rw [← Finset.sum_subset hS_sub]
    · simp only [S, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true, hne_0_1, hne_0_2, hne_1_2, hc0, hc1, hc2]
      fin_cases i <;> (simp [px, q0, q1, q2]; try decide)
    · intro p _ hpS
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hpS
      simp [c, hpS.1, hpS.2.1, hpS.2.2]
  have hpx_in : px ∈ @Finset.filter (Fin 6 → Bool)
      (fun x => ∃ c : (Fin 6 → Bool) → ZMod 3,
        (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * (if p i then (1 : ZMod 3) else 0)) = (if x i then (1 : ZMod 3) else 0))
      (fun x => Classical.propDecidable _) Finset.univ :=
    (@Finset.mem_filter (Fin 6 → Bool) _ (fun x => Classical.propDecidable _) Finset.univ px).mpr ⟨Finset.mem_univ _, c, hsum, hcoord⟩
  rw [h] at hpx_in
  exact hpx_not hpx_in
