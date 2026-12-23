import Proofs.Fragment.Rows
import Proofs.Fragment.Complete

/-! Transport the M2 grammar through the production parser. The proof covers all old successful inputs and both old recovery families. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

variable {p : Page} {m q : Parser} {i j k l : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.declarations.groups diagnostics

variable {a app : syntax.Application} {s : Span} {n : raw.Node} {issue : Option Span}

theorem closeScope (a : At p m p.words.length) (h : Returned m app issue)
    (wait : Machine.Pending m.stack [returnRoot]) (text : Text) :
    ∃ t, Parser.drive m text = .ok t ∧ At p t p.words.length ∧
      t.input.notes = m.input.notes ∧ ParsedRoot t.tree 0#usize ⟨.Application app,issue⟩ := by
  obtain ⟨s,last,step⟩ := nextFrame text a.live wait
  let q := {m with stack := s}
  have rest : Returned q app issue := by
    obtain ⟨⟨order,info,saved⟩,result⟩ := h
    exact ⟨⟨order,info,saved⟩,result⟩
  obtain ⟨t,run,ok⟩ := publish rest
  let z := {q with tree := t}
  have done : Parser.drive m text = Parser.drive z text := by
    apply step
    simp [dispatch,Parser.parse_body,Parser.row,current a.clean.toAligned,sameKind,
      a.endKind,returnRoot]
    exact run
  exact ⟨z,done.trans (return_empty text last),⟨a.clean,a.clock,a.bound,a.live,a.fill,a.nested,
    a.quiet⟩,rfl,ok⟩

theorem admittedCall (input : Input text ⟨.Application a,issue⟩) :
    ∃ d, parser.parse text MAX_NOTICES .Native = .ok d ∧ Image d ⟨.Application a,issue⟩ := by
  obtain ⟨p,t,o,s,bag,nums,parse,clean,script',size,owed,stack,log,_⟩ :=
    prepared input MAX_NOTICES .Native
  obtain ⟨ts,lex,gram⟩ := input.grammar
  have source := Elab.facts input.length lex gram
  have closed : Closed text a issue := input.closed
  have small := size.trans input.length
  rw [parse]
  cases script' with
  | @use first second n u end' eq callee left z ps bs args _ params body arguments
      head leaf items later stream =>
    let app : syntax.Application := ⟨n,params,body,callee,RustM2.extent callee z,arguments⟩
    obtain ⟨front,back,len,silent⟩ := scopeLines stream leaf items
    let r := Recovery.initial t bag .Native o
    have begin : Point p r 0 := ⟨clean,by simp [r,Recovery.initial],Nat.zero_le _,rfl⟩
    have count := countBinders head
    have few : params.val.length ≤ 4096 := by omega
    obtain ⟨m,waiting,drive,ready,checked,atBody,notes,flat,max,c,facts,b,form,ok,title,region⟩ :=
      declaration begin rfl rfl rfl (by simp [r,Recovery.initial,owed.paren]) rfl
        (by simpa [r,Recovery.initial,MAX_NOTICES] using log) front input.length source.decl
        few source.parameters closed.unique head s nums stack silent
    subst waiting
    have callTokens : Segment p (2+ps.length+2+bs.length) second
        (⟨.Name,callee⟩ :: (⟨.Open,left⟩ :: (args ++ [⟨.Close,z⟩]))) := by
      simpa [invocation] using back
    obtain ⟨kind,newLine⟩ := onNextLine region (leafLength leaf) later callTokens
    obtain ⟨q,bodyRun,returning,atCall,quiet,base,limit,cost,filed⟩ :=
      declarationBody (text := text) atBody ready checked ok leaf region kind newLine
        (by omega) small flat max
    rw [title] at filed
    obtain ⟨w,run,atLast,history,row⟩ := supplyRow (text := text) (a := app) atCall filed rfl
      back items newLine len small (by rw [quiet];exact notes) base limit cost
    obtain ⟨v,pending,call⟩ := run _ returning
    have atEnd : At p {w with stack := v} p.words.length :=
      ⟨atLast.clean,atLast.clock,atLast.bound,atLast.live,atLast.fill,atLast.nested,atLast.quiet⟩
    have retained : Returned {w with stack := v} app issue := by
      obtain ⟨⟨order,info,saved⟩,result⟩ := row
      exact ⟨⟨order,info,saved⟩,result⟩
    obtain ⟨z',finished,live,log',root⟩ := closeScope atEnd retained pending text
    have endOfSource : AtEnd p z' ⟨.Application app,issue⟩ := by
      rw [records (a := app) closed] at history
      exact ⟨live,root,by rw [log'];exact history⟩
    exact certified endOfSource source.size (drive.trans (bodyRun.trans (call.trans finished)))

theorem preservation : Preservation := by
  rintro text ⟨w,issue⟩ h
  cases w with
  | Literal v =>
    cases issue with
    | none => exact admittedLiteral h
    | some s =>
      obtain ⟨_,_,rows⟩ := h.grammar
      cases rows
  | Application a => exact admittedCall h

end RustM3.Fragment
