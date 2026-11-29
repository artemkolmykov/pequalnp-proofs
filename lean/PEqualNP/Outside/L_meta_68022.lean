import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68022_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.or, [0, 12]⟩,
      ⟨GateOp.or, [8, 11]⟩,
      ⟨GateOp.or, [7, 14]⟩,
      ⟨GateOp.and, [13, 15]⟩,
      ⟨GateOp.or, [7, 9]⟩,
      ⟨GateOp.and, [3, 17]⟩,
      ⟨GateOp.or, [16, 18]⟩,
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.and, [10, 20]⟩,
      ⟨GateOp.or, [19, 21]⟩,
      ⟨GateOp.and, [1, 6]⟩,
      ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.or, [23, 24]⟩,
      ⟨GateOp.or, [22, 25]⟩,
      ⟨GateOp.and, [4, 9]⟩,
      ⟨GateOp.or, [26, 27]⟩
    ]
    output := 28 }

theorem witness_ok :
    Monotone2 C0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 ∧
    C0.size ≤ 17 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40939040246 (6 * i.val + j.val)) C0 := by
  refine ⟨?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_68022_aux

theorem PEqualNP.Outside.L_meta_68022 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40939040246 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68022_aux.C0, PEqualNP.Outside.L_meta_68022_aux.witness_ok⟩
