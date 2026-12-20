# Impossibility of Hamiltonian Arc Decomposition of `(ZMod 2)³` (`ClaudesCycles` `m = 2`)

[![Palomar Registry](https://img.shields.io/badge/Palomar_Registry-PALOMAR--2026--12--20--000033-blue)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000033&version=1)

Standalone Palomar v0.4 Lean `v4.36.0` formalization of Aubert & Schneider's (1982) impossibility theorem for `m = 2` in Donald E. Knuth's *"Claude's Cycles"* (2026), proving `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2` from `google-deepmind/formal-conjectures` (`FormalConjectures/Paper/ClaudesCycles.lean`) — the sole remaining unformalized theorem in `ClaudesCycles.lean`.

## Highlights
- **Exact Statement Alignment:** `Challenge.lean` and `Solution.lean` match `ClaudesCycles.Vertex`, `bumpAt`, `cubeAdj`, `IsDirectedHamiltonianCycle`, `HasHamiltonianArcDecomposition`, and `cube_hamiltonian_arc_decomposition_impossible_m2` verbatim (`Audit.lean` verifies byte-prefix alignment at compile time).
- **Zero `sorry`s, Zero Custom Axioms, Zero `native_decide` (`Lean.ofReduceBool`):** Uses pure algebra on `Equiv.Perm ((ZMod 2)³)` to reduce every full-support cycle to a non-backtracking `7`-bit word (`128` candidates, `4` valid cycles per initial direction) and discharges the `4 × 4 × 4 = 64` four-vertex face obstruction on `F₀ = {v | v 0 = 0}` inside the pure Lean 4 kernel (`< 400 MB` RAM).

## Build & Verification
```bash
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
lake build
```
