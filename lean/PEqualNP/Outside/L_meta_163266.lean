import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163266

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_163266

theorem PEqualNP.Outside.L_meta_163266 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45036683484201200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_163266.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_163266.witness]
