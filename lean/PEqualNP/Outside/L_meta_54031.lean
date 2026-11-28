import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54031_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit :=
  { gates :=
      [ { op := GateOp.and, inputs := [2, 4] }
      , { op := GateOp.or, inputs := [1, 6] }
      , { op := GateOp.or, inputs := [4, 5] }
      , { op := GateOp.not, inputs := [8] }
      , { op := GateOp.or, inputs := [0, 2] }
      , { op := GateOp.and, inputs := [1, 10] }
      , { op := GateOp.not, inputs := [11] }
      , { op := GateOp.or, inputs := [0, 7] }
      , { op := GateOp.or, inputs := [9, 13] }
      , { op := GateOp.and, inputs := [12, 14] }
      ]
    output := 15 }

lemma wit_fanInTwo : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

lemma wit_size : wit.size ≤ 10 := by
  decide

lemma wit_eval : ∀ i j : Fin 6,
    wit.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (2215613 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end PEqualNP.Outside.L_meta_54031_aux

theorem PEqualNP.Outside.L_meta_54031 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215613 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_54031_aux.wit,
    PEqualNP.Outside.L_meta_54031_aux.wit_fanInTwo,
    PEqualNP.Outside.L_meta_54031_aux.wit_size,
    PEqualNP.Outside.L_meta_54031_aux.wit_eval⟩
