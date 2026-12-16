import Lean.Replay
import Lean.Util.FoldConsts

/- Replay the proofs cited in the text, together with the terms used by their
types and values. The proof modules are data for this program. Its own imports
are only the Lean distribution. Run with the search path in README.md. -/
open Lean

def roots : List Name := [
  `Ramakrishnan.ramakrishnan_degree3_unconditional,
  `Ramakrishnan.real_rogers_transcendence,
  `Ramakrishnan.numberFieldVolumeDetection,
  `Ramakrishnan.ramakrishnan_degree3
]

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def closure (env : Kernel.Environment) (names : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut todo := names
  repeat
    let n :: more := todo | break
    todo := more
    if seen.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"unchecked declaration {n}"
    seen := seen.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      todo := dep :: todo
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throw <| IO.userError s!"unexpected axiom {n}"
    | .inductInfo v => todo := v.all ++ todo
    | .quotInfo _ => todo := `Eq :: todo
    | _ => pure ()
  for n in allowed do
    let some (.axiomInfo _) := seen[n]? | throw <| IO.userError s!"missing axiom {n}"
  return seen

unsafe def main (args : List String) : IO Unit := do
  let auditOnly := args.contains "--audit-only"
  initSearchPath (← findSysroot)
  withImportModules #[{module := `RamakrishnanBorel}] {} fun env => do
    let data ← closure env.toKernelEnv roots
    let mut oaiMods : Std.HashSet Name := {}
    let mut allMods : Std.HashSet Name := {}
    for (n, _) in data do
      if let some idx := env.getModuleIdxFor? n then
        if let some m := env.header.moduleNames[idx.toNat]? then
          allMods := allMods.insert m
          if m.toString.startsWith "OAI." then
            oaiMods := oaiMods.insert m
    IO.println s!"Reachable declarations: {data.size}"
    IO.println s!"Reachable modules: {allMods.size} (OAI modules: {oaiMods.size})"
    IO.println s!"Allowed axioms present: {allowed}"
    (← IO.getStdout).flush
    if auditOnly then
      for name in roots do
        let some (.thmInfo _) := data[name]?
          | throw <| IO.userError s!"missing root theorem {name}"
        IO.println s!"Audited {name}"
      IO.println "Closure audit complete (kernel replay delegated to leanchecker)."
      return
    let empty ← mkEmptyEnvironment 0
    let checked ← empty.toKernelEnv.replay data
    for name in roots do
      let some (.thmInfo thm) := checked.find? name
        | throw <| IO.userError s!"missing replayed theorem {name}"
      let some (.thmInfo original) := data[name]?
        | throw <| IO.userError s!"missing input theorem {name}"
      unless thm.type == original.type && thm.levelParams == original.levelParams do
        throw <| IO.userError s!"type mismatch {name}"
      IO.println s!"Checked {name}"
    IO.println "Fresh kernel replay complete."
