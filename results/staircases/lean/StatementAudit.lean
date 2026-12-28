import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms
import Lean.AddDecl

open Lean Elab Command

-- Check the files that actually supplied each declaration, even when they import
-- other modules with declarations that would also satisfy the requested type.
elab "#require_origin " symbol:ident " from " mod:ident : command => do
  let env ← getEnv
  let some owner := env.getModuleIdxFor? symbol.getId
    | throwError m!"Missing imported declaration {symbol.getId}"
  unless env.getModuleIdx? mod.getId == some owner do
    throwError m!"Expected {symbol.getId} to come from module {mod.getId}."

-- Use the candidate constant itself. No new parameters, proof search,
-- coercions, default arguments or typeclass synthesis at the handoff.
elab "#audit_statement " target:ident " using " attempt:ident " as " checked:ident : command => do
  let .defnInfo g ← getConstInfo target.getId
    | throwError "The frozen goal must be a definition of type Prop."
  unless g.type == mkSort .zero do
    throwError "Expected a closed proposition. Place every binder to the right of :=."
  let .thmInfo s ← getConstInfo attempt.getId
    | throwError "The candidate must be a theorem."
  let out := checked.getId
  if g.levelParams.length != s.levelParams.length then
    throwError "Universe parameter counts differ."
  let levels := g.levelParams.map Level.param
  let goal := mkConst g.name levels
  let proof := mkConst s.name levels
  logInfo m!"Frozen goal {g.name}\n{g.value}"
  logInfo m!"Candidate {s.name}\n{s.type}"
  let deps := (← collectAxioms g.name) ++ (← collectAxioms s.name)
  let extra := deps.filter fun name => ![`propext, `Classical.choice, `Quot.sound].contains name
  if !extra.isEmpty then
    throwError m!"Nonstandard dependencies {extra.toList.eraseDups}"
  liftCoreM <| addDecl <| .thmDecl {
    name := out, levelParams := g.levelParams, type := goal, value := proof }
