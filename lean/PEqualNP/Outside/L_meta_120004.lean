import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120004_aux

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [0, 8] }, { op := GateOp.or, inputs := [4, 9] }, { op := GateOp.or, inputs := [6, 8] }, { op := GateOp.or, inputs := [10, 11] }, { op := GateOp.or, inputs := [0, 12] }, { op := GateOp.not, inputs := [13] }, { op := GateOp.or, inputs := [5, 9] }, { op := GateOp.and, inputs := [14, 15] }, { op := GateOp.and, inputs := [4, 16] }, { op := GateOp.or, inputs := [17, 18] }],
    output := 19 }

theorem fanIn : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

theorem rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18164039 (5 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_120004_aux

theorem PEqualNP.Outside.L_meta_120004 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18164039 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_120004_aux.C, PEqualNP.Outside.L_meta_120004_aux.fanIn, PEqualNP.Outside.L_meta_120004_aux.reads, by decide, PEqualNP.Outside.L_meta_120004_aux.rep⟩
