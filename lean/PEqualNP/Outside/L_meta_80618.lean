import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80618_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C0 : Circuit :=
  { gates := [
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.or, [2, 12]⟩,
      ⟨GateOp.or, [9, 11]⟩,
      ⟨GateOp.or, [8, 14]⟩,
      ⟨GateOp.or, [7, 15]⟩,
      ⟨GateOp.and, [13, 16]⟩,
      ⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.or, [1, 18]⟩,
      ⟨GateOp.or, [9, 10]⟩,
      ⟨GateOp.and, [19, 20]⟩,
      ⟨GateOp.or, [17, 21]⟩,
      ⟨GateOp.or, [0, 5]⟩,
      ⟨GateOp.or, [8, 11]⟩,
      ⟨GateOp.or, [6, 24]⟩,
      ⟨GateOp.and, [23, 25]⟩,
      ⟨GateOp.or, [22, 26]⟩,
      ⟨GateOp.and, [1, 6]⟩,
      ⟨GateOp.or, [27, 28]⟩
    ]
    output := 29 }

theorem witness_ok :
    Monotone2 C0 ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 ∧
    C0.size ≤ 21 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50884961893 (6 * i.val + j.val)) C0 := by
  refine ⟨?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_80618_aux

theorem PEqualNP.Outside.L_meta_80618 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50884961893 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80618_aux.C0, PEqualNP.Outside.L_meta_80618_aux.witness_ok⟩
