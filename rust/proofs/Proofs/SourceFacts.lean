import Proofs.Lexer


/-! Every name is backed by its source slice. Each ordinary slot has a distinct start. -/

namespace RustM2

open Aeneas.Std katlang_kernel

namespace Parsing

theorem leaf_first {arg ts e} (h : Leaf arg ts e) :
    ∃ t tail, ts = t::tail ∧ t.span.start = e.span.start ∧ t.kind ≠ .Close ∧ t.kind ≠ .Line := by
  cases h <;> exact ⟨_,_,rfl,rfl,by simp⟩

theorem argument_first {ts a} (h : Argument ts a) :
    ∃ x ys, ts = x::ys ∧ x.span.start = a.expression.span.start ∧ x.kind ≠ .Close := by
  cases h with
  | one leaf | spread leaf _ =>
    obtain ⟨x,ys,rfl,start,ne,_⟩ := leaf_first leaf
    exact ⟨_,_,rfl,start,ne⟩

end Parsing

namespace Elab

def BodyAt (t : Text) : syntax.Term → Prop
  | .Literal _ => True
  | .Reference id => NameAt t id
  | .Nullary _ => False

def ArgAt (t : Text) : syntax.Term → Prop
  | .Literal _ => True
  | .Nullary id => NameAt t id
  | .Reference _ => False

def starts (xs : ArgsList) := xs.map fun a => a.expression.span.start

def WellNamed (t : Text) (ps : List syntax.Parameter) : Prop :=
  ∀ p ∈ ps, NameAt t p.name

structure SourceFacts (t : Text) (a : syntax.Application) : Prop where
  decl : NameAt t a.name
  useSite : NameAt t a.callee
  body : BodyAt t a.body.term
  parameters : WellNamed t a.parameters.val
  args : ∀ x ∈ a.arguments.val, ArgAt t x.expression.term
  distinct : (starts a.arguments.val).Nodup
  size : a.arguments.val.length ≤ 4096

def Ids (t : Text) (ts : List Tok) : Prop := ∀ n, (⟨.Name,n⟩ : Tok) ∈ ts → NameAt t n

variable {t : Text} {ts us : List Tok}

theorem Ids.left (h : Ids t (ts ++ us)) : Ids t ts :=
  fun n m => h n (List.mem_append_left _ m)

theorem Ids.right (h : Ids t (ts ++ us)) : Ids t us :=
  fun n m => h n (List.mem_append_right _ m)

theorem Ids.tail {x} (h : Ids t (x::ts)) : Ids t ts :=
  fun n m => h n (List.mem_cons_of_mem _ m)

theorem Ids.first {n} (h : Ids t (⟨.Name,n⟩::ts)) : NameAt t n := h n (by simp)

theorem leaf {e arg} (h : Leaf arg ts e) (ids : Ids t ts) :
    if arg then ArgAt t e.term else BodyAt t e.term := by
  induction h with
  | boolean | empty => split <;> trivial
  | parameter | call => exact ids.first
  | group _ ih => exact ih ids.left.tail

theorem heads {ps} (h : Head ts ps) (ids : Ids t ts) : WellNamed t ps := by
  have one {ws p} (elt : Parameter ws p) (ns : Ids t ws) : NameAt t p.name := by
    cases elt with
    | fixed => exact ns.first
    | collect => exact ns.tail.first
  cases h with
  | nil => simp [WellNamed]
  | some h =>
    induction h with
    | one p => simpa [WellNamed] using one p ids
    | more p _ ih =>
      intro x mem
      rcases List.mem_cons.mp mem with rfl|hx
      · exact one p ids.left
      · exact ih ids.right.tail x hx

private theorem slot {a} (h : Argument ts a) (ids : Ids t ts) :
    ArgAt t a.expression.term ∧
      [a.expression.span.start].Sublist (ts.map (·.span.start)) := by
  constructor
  · cases h with
    | one elt => exact leaf elt ids
    | spread elt _ => exact leaf elt ids.left
  obtain ⟨x,ys,rfl,start,_⟩ := Parsing.argument_first h
  rw [← start,List.map_cons]
  exact List.Sublist.cons_cons _ (List.nil_sublist _)

theorem slots {args} (h : Sep Argument ts args) (ids : Ids t ts) :
    (∀ a ∈ args, ArgAt t a.expression.term) ∧ (starts args).Sublist (ts.map (·.span.start)) := by
  induction h with
  | one p => exact ⟨by simpa using (slot p ids).1,(slot p ids).2⟩
  | more p _ ih =>
    obtain ⟨first,sub⟩ := slot p ids.left
    obtain ⟨rest,tail⟩ := ih ids.right.tail
    rw [List.map_append,List.map_cons]
    refine ⟨?_,sub.append (tail.cons _)⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|hx
    · exact first
    exact rest x hx

theorem arguments {r args issue} (h : Args r ts args issue) (ids : Ids t ts) :
    (∀ a ∈ args, ArgAt t a.expression.term) ∧ (starts args).Sublist (ts.map (·.span.start)) := by
  cases h with
  | nil => exact ⟨by simp,List.nil_sublist _⟩
  | some h => exact slots h ids
  | trailing h =>
    obtain ⟨all,sub⟩ := slots h ids.left
    rw [List.map_append]
    exact ⟨all,sub.trans (List.sublist_append_left _ _)⟩

theorem facts {a issue} (small : t.val.length ≤ 4096) (lex : Spells 0 t.val ts)
    (parse : Rows ts ⟨.Application a,issue⟩) : SourceFacts t a := by
  have ids : Ids t ts := names_lexed t lex
  cases parse with
  | @call before after between n l r eq lf c o z ps bs args _ params body actual head expr kind =>
    have ns := ids.left.left
    have ms := ns.left.left
    have ds := ms.left.left.left
    obtain ⟨all,sub⟩ := arguments kind ns.right
    refine ⟨ds.left.left.right.first,ns.left.right.first,leaf expr ms.left.left.right,heads head ds.left.right,
      all,?_,?_⟩
    · have uniq := lex.distinct
      simp only [List.map_append,List.nodup_append] at uniq
      exact uniq.1.1.2.1.sublist sub
    · have hl := lex.count
      have count := sub.length_le
      simp only [List.length_map,starts] at count
      simp only [List.length_append] at hl
      change actual.val.length ≤ 4096
      omega

end Elab
end RustM2
