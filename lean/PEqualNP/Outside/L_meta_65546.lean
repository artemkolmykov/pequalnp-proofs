import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65546_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 3]⟩,
      ⟨GateOp.or, [5, 7]⟩,
      ⟨GateOp.and, [10, 11]⟩,
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [5, 6]⟩,
      ⟨GateOp.and, [13, 14]⟩,
      ⟨GateOp.or, [12, 15]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [5, 8]⟩,
      ⟨GateOp.and, [17, 18]⟩,
      ⟨GateOp.or, [16, 19]⟩,
      ⟨GateOp.and, [1, 8]⟩,
      ⟨GateOp.and, [4, 9]⟩,
      ⟨GateOp.or, [21, 22]⟩,
      ⟨GateOp.or, [20, 23]⟩
    ]
    output := 24 }

theorem witness_ok :
    Monotone2 C0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 ∧
    C0.size ≤ 15 ∧
    Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358407 (5 * i.val + j.val)) C0 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_65546_aux

theorem PEqualNP.Outside.L_meta_65546 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358407 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65546_aux.C0, PEqualNP.Outside.L_meta_65546_aux.witness_ok⟩
