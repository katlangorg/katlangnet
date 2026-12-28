import Relations.Occurrence
import Relations.Storage
import Relations.Messages

/-! Any declaration reached by an M3 path has an owning physical
scope. No caller-supplied group handle is needed. A path through an
unselected clause and a dot fallback are both ordinary paths here. -/

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel RustM3 Storage Clauses

def Reached (t : raw.Tree) : Element → Prop
  | .scope s => ∃ id, Reads t (.body id) (.scope s)
  | .arm a => ∃ c, Reads t (.clause c) (.arm a)
  | .term x => ∃ n, Reads t (.node n) (.term x)
  | .form f => ∃ q, Reads t (.form q) (.form f)
  | .declaration p => ∃ (id : raw.Body), ∃ b x, t.bodies.val[id.val]? = some b ∧
      x ∈ b.declarations.val ∧ Reads t (.declaration x) (.declaration p)

variable {tree : raw.Tree} {e : Syntax.Expression}

private theorem fromNodes {xs es} (h : Reads tree (.nodes xs) (.rows es))
    (m : e ∈ es) : Reached tree (.term e) := by
  induction es generalizing xs with
  | nil => cases m
  | cons y ys ih =>
    cases h with
    | rows_cons first more =>
      rcases List.mem_cons.mp m with rfl|sub
      · exact ⟨_,first⟩
      exact ih more sub

private theorem fromBundle {xs es} (h : Reads tree (.bundle xs) (.rows es))
    (m : e ∈ es) : Reached tree (.term e) := by
  cases h with
  | bundle _ items => exact fromNodes items m

private theorem fromLinks {xs es pair} (h : Reads tree (.links xs) (.links es))
    (m : pair ∈ es) : Reached tree (.term pair.2) := by
  induction es generalizing xs with
  | nil => cases m
  | cons y ys ih =>
    cases h with
    | links_cons first more =>
      rcases List.mem_cons.mp m with rfl|sub
      · exact ⟨_,first⟩
      exact ih more sub

private theorem fromDecls {xs es p} (h : Reads tree (.declarations xs) (.declarations es))
    (m : p ∈ es) : ∃ x ∈ xs, Reads tree (.declaration x) (.declaration p) := by
  induction es generalizing xs with
  | nil => cases m
  | cons y ys ih =>
    cases h with
    | decls_cons first more =>
      rcases List.mem_cons.mp m with rfl|sub
      · exact ⟨_,by simp,first⟩
      obtain ⟨x,seen,read⟩ := ih more sub
      exact ⟨x,List.mem_cons_of_mem _ seen,read⟩

private theorem fromArms {xs es p} (h : Reads tree (.branches xs) (.branches es))
    (m : p ∈ es) : Reached tree (.arm p) := by
  induction es generalizing xs with
  | nil => cases m
  | cons y ys ih =>
    cases h with
    | branches_cons first more =>
      rcases List.mem_cons.mp m with rfl|sub
      · exact ⟨_,first⟩
      exact ih more sub

theorem reached {d : raw.Document} {root x} (start : Storage.Corresponds d (some root))
    (path : Clauses.Within root x) : Reached d.tree x := by
  induction path with
  | rootHere =>
    cases h : d.root with
    | none => simp [Storage.Corresponds,h] at start
    | some i => exact ⟨i,by simpa [Storage.Corresponds,h] using start⟩
  | opening _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | body _ os _ _ => exact fromBundle os m
  | row _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | body _ _ _ es => exact fromBundle es m
  | member _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | body get _ ds _ =>
      obtain ⟨x,mem,seen⟩ := fromDecls ds m
      exact ⟨_,_,x,get,mem,seen⟩
  | property _ ih =>
    obtain ⟨_,_,_,_,_,read⟩ := ih
    cases read with
    | property b => exact ⟨_,b⟩
  | assignment _ ih =>
    obtain ⟨_,_,_,_,_,read⟩ := ih
    cases read with
    | assignment _ b => exact ⟨_,b⟩
  | branch _ m ih =>
    obtain ⟨_,_,_,_,_,read⟩ := ih
    cases read with
    | group _ arms => exact fromArms arms m
  | body _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | clause _ b => exact ⟨_,b⟩
  | inspect _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | node _ f => exact ⟨_,f⟩
  | block _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | block x => exact ⟨_,x⟩
  | grace _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | grace x => exact ⟨_,x⟩
  | capture _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | capture rows => exact fromBundle rows m
  | list _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | list rows => exact fromBundle rows m
  | call _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | call f rows =>
      rcases List.mem_cons.mp m with rfl|sub
      · exact ⟨_,f⟩
      exact fromBundle rows sub
  | dot _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | dot r args f =>
      rcases List.mem_cons.mp m with rfl|rest
      · exact ⟨_,r⟩
      rcases List.mem_cons.mp rest with rfl|sub
      · exact ⟨_,f⟩
      cases args with
      | absent => cases sub
      | present rows => exact fromBundle rows sub
  | project _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | project f rows =>
      rcases List.mem_cons.mp m with rfl|sub
      · exact ⟨_,f⟩
      exact fromBundle rows sub
  | spread _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | spread e => exact ⟨_,e⟩
  | unary _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | unary e => exact ⟨_,e⟩
  | left _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | binary a _ => exact ⟨_,a⟩
  | right _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | binary _ b => exact ⟨_,b⟩
  | first _ ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | comparison e _ => exact ⟨_,e⟩
  | link _ m ih =>
    obtain ⟨_,read⟩ := ih
    cases read with
    | comparison _ cs =>
      cases cs with
      | chain _ xs => exact fromLinks xs m

end RustM4.CoreView
