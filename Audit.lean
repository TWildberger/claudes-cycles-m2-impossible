module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Byte-Prefix Audit (`Audit.lean`)

Verifies at elaboration time that:
1. `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2` depends solely on standard Lean
   axioms inside `{propext, Classical.choice, Quot.sound}` (with zero `sorryAx` and zero
   `Lean.ofReduceBool` / `native_decide` compiler-trust axioms).
2. `Challenge.lean` and `Solution.lean` share identical declaration signatures from
   `namespace ClaudesCycles` through `¬ HasHamiltonianArcDecomposition 2 := by` via a compile-time
   `startsWith` template prefix check.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let axioms ← collectAxioms ``ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    if ax ∉ allowed then
      throwError m!"Disallowed axiom in ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startTag := "namespace ClaudesCycles"
  let marker := "    ¬ HasHamiltonianArcDecomposition 2 := by"
  let chalTail := (chalSrc.splitOn startTag).drop 1
  let solTail := (solSrc.splitOn startTag).drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn marker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ marker)) then
        throwError "Solution.lean declaration block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Marker missing in Challenge.lean"
  | _, _ => throwError "Expected single declaration block in Challenge.lean and Solution.lean"

#check ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2
#print axioms ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2
