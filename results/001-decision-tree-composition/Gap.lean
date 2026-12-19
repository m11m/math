import Example

namespace DecisionTree.Example

/-- For two blocks, one query suffices in the weighted outer problem
but no one-query tree solves the composition. -/
theorem gap :
    Band test allow 1 1 ∧
    Wins (whole (fun _ : Fin 2 => 1)) (promised (diagonal false true)) 1 ∧
    ¬ Wins (block (fun _ : Fin 2 => test)) (consensus allow false true) 1 :=
  ⟨bit, (one (0 : Fin 2) 1).mpr (by decide),
    fun h => (by decide : ¬ 2 ≤ 1) ((many 2 1 (by decide)).mp h)⟩

end DecisionTree.Example
