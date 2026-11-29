import Lake
open Lake DSL

package lean_f1 where

/-- Hand-written definitions, tactic and generic lemmas. -/
@[default_target] lean_lib F1Core where
  roots := #[`F1.Defs, `F1.Tac, `F1.Unique, `F1.Bridge]

/-- Generated leaf lemmas and per-case theorems (gen/gen235.py). -/
@[default_target] lean_lib F1Gen where
  roots := #[]
  globs := #[.submodules `F1.Gen]

/-- The zone theorem in cell coordinates (needs the full generated set: gen235.py all). -/
@[default_target] lean_lib F1Top where
  roots := #[`F1.ZoneCell]

/-- Reflective checker (hand-written): linear forms, certificates, symbolic evaluator, soundness. -/
lean_lib F1Reflect where
  roots := #[]
  globs := #[.submodules `F1.Reflect]

/-- Generated reflective case data and case theorems (gen/gen235r.py). -/
lean_lib F1Gen2 where
  roots := #[]
  globs := #[.submodules `F1.Gen2]

/-- Generic reflective checker (hand-written): Prog, run/sym, sym_sound, trees. -/
lean_lib F1G where
  roots := #[]
  globs := #[.submodules `F1.G]

/-- Lean transcriptions of the lp44 families (hand-written) and family theorems. -/
lean_lib F1Fam where
  roots := #[]
  globs := #[.submodules `F1.Fam]

/-- Generated case data and case theorems for the families (gen/genr.py). -/
lean_lib F1Gen3 where
  roots := #[]
  globs := #[.submodules `F1.Gen3]
