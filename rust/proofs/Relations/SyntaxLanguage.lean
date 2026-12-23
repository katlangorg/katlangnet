import Relations.ScopeGrammar

/-! Whole-source relation and structural limits. Each path is measured on the resulting ordered tree. The first excessive path wins over output checks. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel lexer diagnostics Layout Storage

inductive Spine where
  | join (weight : Nat) (nearest missing : Option Span) (children : List Spine)

def branch (n : Nat) (children : List Spine) := Spine.join n none none children

def anchor (h : Syntax.Head) (body : Syntax.Scope) : Option Span :=
  if !h.parameters.isEmpty && (output body).isEmpty then
    some (((flattened h.parameters).filterMap patternName).headD h.nameSpan)
  else none

mutual
  def parameters (ps : List Pat) := branch (if ps.isEmpty then 0 else 1) (nested ps)
  def nested : List Pat → List Spine
    | [] => []
    | .seq ps _ :: more | .list ps _ :: more => parameters ps :: nested more
    | _::more => nested more
end

def patternWeight (ps : List Pat) : Nat := match ps with
  | [p] => if structural p then 1 else 0
  | _ => 1

def termWeight : Syntax.Form → Nat
  | .capture _ | .call .. | .dot _ _ (some _) _ => 2
  | _ => 1

mutual
  def walk : Term → Spine
    | .mk f site => .join (termWeight f) site.extent none (beneath f)
  def beneath : Syntax.Form → List Spine
    | .grace e .. | .unary _ e | .spread e _ => [walk e]
    | .block s => [branch 1 (contents s)]
    | .binary _ a b => [walk a,walk b]
    | .comparison a links => walk a :: chain links
    | .project a items | .call a items => walk a :: terms items
    | .dot a _ none f => [walk a,walk f]
    | .dot a _ (some args) f => walk a :: walk f :: terms args
    | .list items | .capture items => terms items
    | .num _ | .string .. | .boolean _ | .empty | .resolve _ | .placeholder | .load => []
  def chain : List Link → List Spine
    | [] => []
    | (_,e)::links => walk e :: chain links
  def terms : List Term → List Spine
    | [] => []
    | e :: es => walk e :: terms es
  def contents : Syntax.Scope → List Spine
    | .mk os ds rows _ => terms os ++ declarations ds ++ terms rows
  def declarations : List Syntax.Declaration → List Spine
    | [] => []
    | .single _ s .. :: ds => branch 1 (contents s) :: declarations ds
    | .assignment _ _ _ s :: ds => branch 1 (contents s) :: branch 7 [] :: declarations ds
    | .clauses g (.mk h s) rest :: ds =>
      let family := match g.kind with
        | .Ordinary =>
          Spine.join 1 none (anchor h s) (contents s ++ [parameters h.parameters])
        | .Conditional =>
          branch 1 (branch (patternWeight h.parameters) [parameters h.parameters] ::
            branch 1 (contents s) :: alternatives rest)
      family :: declarations ds
  def alternatives : List Syntax.Arm → List Spine
    | [] => []
    | .mk h s :: more =>
      branch (patternWeight h.parameters) [parameters h.parameters] ::
        branch 1 (contents s) :: alternatives more
end

structure Entry where
  height : Nat
  blame : Option Span
  missing : Option Span

mutual
  def route (depth : Nat) (nearest : Option Span) : Spine → List Entry
    | .join w loc pending children =>
      let site := loc.or nearest
      ⟨depth+w,site,pending⟩ :: routes (depth+w) site children
  def routes (depth : Nat) (nearest : Option Span) : List Spine → List Entry
    | [] => []
    | t :: ts => route depth nearest t ++ routes depth nearest ts
end

def weightedPaths (root : Syntax.Scope) := route 0 none (branch 1 (contents root))

def finalTree (p : Point) (root : Syntax.Scope) : Outcome :=
  let paths := weightedPaths root
  if let some atLimit := paths.find? (fun v => decide (640 < v.height)) then
    let d : Message := ⟨.simple .Structure (by trivial),atLimit.blame,.Error⟩
    ⟨none,p.reserved,none,p.notes ++ [d]⟩
  else
    let missing := paths.filterMap (fun v => v.missing.map (fun loc => report .MissingOutput loc))
    let height := paths.foldl (fun h v => max h v.height) 0
    ⟨some root,p.reserved,some height,p.notes ++ missing⟩

def stopped (p : Point) : Outcome := ⟨none,p.reserved,none,p.notes⟩

def finishes (s : Source) : Conclusion Point Syntax.Scope → Outcome → Prop
  | .halted p,o => o = stopped p ∧ (p.notes.any isError = true)
  | .endOf p root,o => p.index = s.page.words.length ∧ p.expected = [] ∧
    p.nesting = 0 ∧ o = finalTree p root

def whole (s : Source) (out : Outcome) : Prop :=
  ∃ result, Derives (syntaxRules s) (syntaxRules s (.scope .file {})) {} result ∧
    finishes s result out

def language : Language := fun text ts ns profile out =>
  if text.val.length ≤ 2097152 then
    ∃ s, OnPage s text ts ns profile ∧ whole s out
  else ts = [] ∧ ns = [] ∧ out = stopped {}

end RustM3.Grammar
