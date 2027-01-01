import Proofs.M4.SourceSheetMovesTransfer

/-! The actor is reached with the exact premises of Detection. No
cost, answer, projection or totality theorem is assumed. -/

namespace RustM4.Sheet.SourceSheetMoves.Example

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open RustM4.SourceRuns

private abbrev glyph (i : Nat) (a : i ≤ UScalar.cMax .Usize := by decide)
    (b : i+1 ≤ UScalar.cMax .Usize := by decide) : Span :=
  ⟨UScalar.ofNat i a,UScalar.ofNat (i+1) b⟩

private theorem witness :
    ∃ (p : Parsed) (w : syntax.Application) (arg : syntax.Expression), Input sample p ∧
      issueFor p = none ∧ p.worksheet = .Application w ∧ w.arguments.val = [⟨arg,true⟩] ∧
      w.body.term = .Literal (.Boolean true) := by
  let ps := alloc.vec.Vec.new syntax.Parameter
  let arg : syntax.Expression := ⟨.Literal (.Boolean true),extent (glyph 11) (glyph 14)⟩
  let args := alloc.vec.Vec.from [syntax.Argument.mk arg true] (by simp; scalar_tac)
  let body : syntax.Expression := ⟨.Literal (.Boolean true),extent (glyph 4) (glyph 7)⟩
  let w : syntax.Application := ⟨glyph 0,ps,body,glyph 9,extent (glyph 9) (glyph 16),args⟩
  refine ⟨⟨.Application w,none⟩,w,arg,⟨by decide,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · refine ⟨_,?_,Rows.call (before := []) (after := []) (between := [])
      (l := glyph 1) (r := glyph 2) (eq := glyph 3) (lf := glyph 8) (o := glyph 10)
      (n := glyph 0) (c := glyph 9) (z := glyph 16)
      ps body args .nil (.boolean (s := extent (glyph 4) (glyph 7)) (b := true))
      (.some (.one (.spread (star := glyph 15)
        (.boolean (s := extent (glyph 11) (glyph 14)) (b := true)) rfl)))⟩
    repeat first
      | exact Spells.nil _
      | refine Spells.symbol (by constructor) rfl rfl ?_
      | refine Spells.word (rest := []) (by unfold letter; decide) (by simp)
          (by simp; unfold constituent letter; decide) (.id (by decide)) rfl rfl ?_
      | refine Spells.word (rest := [114#u16,117#u16,101#u16]) (by unfold letter; decide)
          (by simp; unfold constituent letter; decide)
          (by simp; unfold constituent letter; decide) (.yes (by decide)) rfl rfl ?_

  · change Closed sample w none
    refine ⟨by decide,rfl,?_,by decide,?_,.inr rfl⟩
    · simp [w,args,arg]
    simp [w,body]

private theorem arrival {o : Opening} (same : o.t = sample) :
    ∃ a : Settled o, Tested o.s a.f a.a := by
  obtain ⟨v,start',ok⟩ := Option.bind_eq_some_iff.mp checked
  unfold start at start'
  obtain ⟨d,parse,start'⟩ := Option.bind_eq_some_iff.mp start'
  obtain ⟨l,load,start'⟩ := Option.bind_eq_some_iff.mp start'
  obtain ⟨⟨a,_⟩,begun,eq⟩ := Option.bind_eq_some_iff.mp start'
  cases Option.some.inj eq
  have input : Slc Num text o.t := by
    rw [same]
    exact SourceRuns.Lists.of (nums_items sample.val)
  obtain ⟨doc,get,link⟩ := KernelRuns.parser.parse.same _ o.t input 1000 lexer.MAX_NOTICES (by rw [lexer.MAX_NOTICES]; rfl) _
    .Native .Native _ parse
  obtain ⟨_,get',acq,_⟩ := o.entry.acquired
  cases Result.ok_injective (get'.symm.trans get)
  obtain ⟨_,got,both⟩ := KernelRuns.acquire.same _ o.t input _ _ link _ .Native .Native _
    blank SourceRuns.Lists.empty _ ordinary policy_same _ none .none _ load
  cases Result.ok_injective (got.symm.trans acq)
  obtain ⟨_,began,match_⟩ := KernelRuns.begin.same _ _ both _ begun
  rw [o.start.run] at began
  cases Result.ok_injective began
  cases match_ with
  | mk _ _ paired =>
    obtain ⟨s,f,k,m,run,test⟩ := transfer paired ok
    exact ⟨⟨s,f,k,m,run⟩,test⟩

private theorem answers {o : Opening} {s : Settled o} {w : syntax.Application}
    (call : o.p.worksheet = .Application w) (body : w.body.term = .Literal (.Boolean true))
    (ok : Tested o.s s.f s.a) : Answers s := by
  constructor
  · intro d hd i e n r _ _ read
    have one := ok.reads n d.prop.name (by rw [o.start.fields.table]; exact read)
    have first := ok.first o.x (by rw [o.start.fields.table]; exact (way o).body)
    obtain ⟨_,_,_,load⟩ := o.entry.acquired
    have scene := load.scene
    rw [hd,call] at scene
    cases scene with
    | call _ main _ =>
      rw [main.members,List.getElem?_cons_zero] at first
      rw [one,Option.some.inj first]
      exact ok.direct
  intro d hd k read _
  obtain ⟨a,hw,cl⟩ := invocation hd
  cases syntax.Worksheet.Application.inj (hw.symm.trans call)
  have shape := cl.item
  obtain ⟨x,hit,kind⟩ := read
  generalize w.body = b at shape body
  cases shape with
  | constant get atom =>
    cases Option.some.inj (get.symm.trans hit)
    rw [kind] at atom
    cases atom
  | read => cases body

theorem reached : ∃ (o : Opening) (q : Edited o), o.t = sample ∧ SingleSpread o ∧
    Share o q.a 2 ∧ q.f.settled = true ∧ Answers q.toSettled := by
  obtain ⟨p,w,arg,input,clean,call,spread,body⟩ := witness
  obtain ⟨a,analysis,_⟩ := accepted
  obtain ⟨d,b,g,v,q,l,z,h⟩ := stages input analysis
  obtain ⟨x,row,c,load⟩ := h.loaded input clean
  have entry : Entered sample p g l x row c := ⟨input,clean,d,h.read,h.load,load⟩
  obtain ⟨m,s,start⟩ := h.opened load (SourceSheetBudget.source_sheet_budget entry)
  let o : Opening := ⟨sample,p,g,l,x,row,c,m,s,entry,start⟩
  have path := h.run
  rw [passes,start.run,bind_ok] at path
  simp only [uncurry_apply_pair] at path
  obtain ⟨r,run,_⟩ := returned path
  obtain ⟨first,next⟩ := route o run
  obtain ⟨actual,tested⟩ := arrival (o := o) rfl
  have align : first = actual := by
    have same := Result.ok_injective (first.settle.symm.trans actual.settle)
    cases first
    cases actual
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    rfl
  subst actual
  have room := tested.room o start.fields.clock
  obtain ⟨done,eq,_⟩ := next room.clear
  subst first
  exact ⟨o,done,rfl,⟨w,arg,call,spread⟩,room,tested.ready,answers (s := done.toSettled) call body tested⟩

end RustM4.Sheet.SourceSheetMoves.Example

namespace RustM4.Sheet.SourceSheetMoves
open SourceSheetResolution

theorem not_detection : ¬Detection := by
  intro claim
  obtain ⟨_,q,_,shape,room,settled,answers⟩ := Example.reached
  obtain ⟨_,u,carries,_⟩ := claim q.toDetected room settled answers
  exact no_carries shape (detected q.toDetected room.clear answers) u carries

end RustM4.Sheet.SourceSheetMoves
