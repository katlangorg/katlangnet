import KatLangRust
import Lean

/-! Export compiled theorem statements or M4 obligations and every
local definition they reference. The same encoder reads the reviewed
M3 build and the current build. This inspection runs outside the proof
declarations. -/

open Lean

namespace ClaimSurface

private def universeKey (params : List Name) : Level → String
  | .zero => "0"
  | .succ u => "s(" ++ universeKey params u ++ ")"
  | .imax a b => "i(" ++ universeKey params a ++ "," ++ universeKey params b ++ ")"
  | .max a b => "m(" ++ universeKey params a ++ "," ++ universeKey params b ++ ")"
  | .param n => "p" ++ toString (params.idxOf n)
  | .mvar v => "?" ++ v.name.toString

/-- Intern nodes by their exact encoding. The expression cache avoids
revisiting shared subexpressions. Ignore only binder names, binder
presentation, and metadata. Bound variables retain their de Bruijn indices. -/
private structure Nodes where
  cache : ExprStructMap Nat := {}
  index : Std.HashMap String Nat := {}
  table : Array String := #[]

private def intern (s : String) : StateM Nodes Nat := do
  if let some id := (← get).index[s]? then return id
  let id := (← get).table.size
  modify fun a => { a with table := a.table.push s, index := a.index.insert s id }
  return id

private def encode (params : List Name) (e : Expr) : StateM Nodes Nat := do
  if let some id := (← get).cache.get? e then return id
  let level := universeKey params
  let id ← match e with
    | .bvar i => intern s!"b{i}"
    | .fvar v => intern s!"f{v.name}"
    | .mvar v => intern s!"?{v.name}"
    | .sort u => intern ("s" ++ level u)
    | .const n us => intern ("c" ++ (toJson (n.toString, us.map level)).compress)
    | .app f x => do intern s!"a{← encode params f},{← encode params x}"
    | .lam _ t b _ => do intern s!"l{← encode params t},{← encode params b}"
    | .forallE _ t b _ => do intern s!"p{← encode params t},{← encode params b}"
    | .letE _ t v b _ => do intern s!"e{← encode params t},{← encode params v},{← encode params b}"
    | .lit (.natVal n) => intern s!"n{n}"
    | .lit (.strVal s) => intern ("t" ++ s)
    | .mdata _ x => encode params x
    | .proj n i x => do intern s!"r{← encode params x},{i},{n}"
  modify fun a => { a with cache := a.cache.insert e id }
  return id

/-- Include the constructors of each inductive family, the reduction rules
of recursors and the bodies of opaque constants. A theorem contributes its
statement. Its proof term has a separate axiom and independence audit. -/
private def contents (c : ConstantInfo) : String × List Name × List Expr :=
  match c with
  | .defnInfo d => ("def", [], [d.value])
  | .opaqueInfo d => ("opaque", [], [d.value])
  | .thmInfo _ => ("theorem", [], [])
  | .inductInfo d => (s!"inductive {d.numParams} {d.numIndices}", d.all ++ d.ctors, [])
  | .ctorInfo d => (s!"constructor {d.cidx} {d.numParams} {d.numFields}", [d.induct], [])
  | .recInfo d => (s!"recursor {d.numParams} {d.numIndices} {d.numMotives} {d.numMinors} {d.k}",
      d.all ++ d.rules.map (·.ctor), d.rules.map (·.rhs))
  | .axiomInfo _ => ("axiom", [], [])
  | .quotInfo _ => ("quotient", [], [])

private def exportClaims (env : Environment) (input : String) (out : IO.FS.Handle) : IO Unit := do
  let mut todo : List Name := []
  if input == "RustM4\n" then
    -- Discover obligations from the compiled relations, independently of
    -- the status log. Include every public nullary proposition, even one
    -- declared as a structure, and irrespective of any proof of it.
    for mod in env.header.moduleNames, data in env.header.moduleData do
      unless (`Relations).isPrefixOf mod do continue
      for ci in data.constants do
        let n := ci.name
        if isPrivateName n || n.isInternal || !(`RustM4).isPrefixOf n then continue
        if ci.type == .sort .zero then todo := n :: todo
    out.putStrLn (toJson (todo.map Name.toString)).compress
  else
    for line in (input.trimAscii.toString.splitOn "\n").drop 1 do
      let n := (line.takeWhile (· != '\t')).toString.toName
      unless (env.find? n).any (·.isTheorem) do throw <| IO.userError s!"Unknown claim {n}"
      todo := n :: todo
  let localDecl (n : Name) : Bool := Id.run do
    let some idx := env.getModuleIdxFor? n | return false
    let mod := env.header.moduleNames[idx.toNat]!
    return [`Proofs, `Relations, `Generated, `KatLangRust].any (·.isPrefixOf mod)
  let mut seen : NameSet := {}
  while let n :: more := todo do
    todo := more
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
    let (kind, names, bodies) := contents c
    let terms := c.type :: bodies
    let refs := (names ++ terms.flatMap (·.getUsedConstants.toList)).filter localDecl
    todo := refs ++ todo
    let (roots, nodes) := (terms.mapM (encode c.levelParams)).run {}
    let row := Json.mkObj [
      ("name", toJson n.toString), ("kind", toJson kind),
      ("universes", toJson c.levelParams.length), ("names", toJson (names.map Name.toString)),
      ("roots", toJson roots), ("terms", toJson nodes.table),
      ("refs", toJson (refs.map Name.toString))]
    out.putStrLn row.compress

set_option maxHeartbeats 800000000 in
run_cmd do
  let some input ← IO.getEnv "KATLANG_CLAIM_MAP" | throwError "Missing input table"
  let some output ← IO.getEnv "KATLANG_CLAIM_SURFACE" | throwError "Missing output file"
  let env ← getEnv
  let rows ← IO.FS.readFile input
  IO.FS.withFile output .write (exportClaims env rows)

end ClaimSurface
