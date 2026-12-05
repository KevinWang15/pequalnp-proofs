import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161231

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_161231

theorem PEqualNP.Outside.L_meta_161231 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225176798089167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_161231.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_161231.witness]
