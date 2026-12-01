import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119996_aux

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [{ op := GateOp.not, inputs := [7] }, { op := GateOp.and, inputs := [0, 10] }, { op := GateOp.or, inputs := [3, 9] }, { op := GateOp.or, inputs := [4, 8] }, { op := GateOp.or, inputs := [11, 13] }, { op := GateOp.or, inputs := [5, 12] }, { op := GateOp.or, inputs := [6, 13] }, { op := GateOp.and, inputs := [15, 16] }, { op := GateOp.or, inputs := [12, 14] }, { op := GateOp.not, inputs := [18] }, { op := GateOp.or, inputs := [17, 19] }],
    output := 20 }

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160868 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_119996_aux

theorem PEqualNP.Outside.L_meta_119996 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160868 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_119996_aux.C, PEqualNP.Outside.L_meta_119996_aux.fanIn, PEqualNP.Outside.L_meta_119996_aux.reads, by decide, PEqualNP.Outside.L_meta_119996_aux.rep⟩
