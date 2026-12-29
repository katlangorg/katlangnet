import Proofs.M4.BodyState

/-! The two raw signature repairs rebind an excessive collector or
invalid meta parameter in place. In both cases the spelling remains
the one found at that exact position in the old pattern list. -/

namespace RustM4.ParserRoom.Entries

open Aeneas.Std katlang_kernel RustM3 Access.Root parser.signatures

variable {u : Units} {d : raw.Document} {a b : raw.Tree}

private theorem remove_meta (id) : ∀ a i,
    Returns (fun b => Entries u d a → Entries u d b) (remove_level_meta_loop a id i) := by
  apply remove_level_meta_loop.fixpoint_induct id
    (motive := fun loop => ∀ a i, Returns (fun b => Entries u d a → Entries u d b) (loop a i))
  · frame_admissible
  intro loop ih a i out run ok
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨x,read,run⟩ := returned run
  have valid := ok.pattern read
  obtain ⟨mid,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  apply ih mid j out run
  cases x
  case' Bind =>
    obtain ⟨metaBinder,_,adjust⟩ := returned adjust
    cases metaBinder
    case true => exact ok.rebind adjust valid
  all_goals cases Result.ok_injective adjust;exact ok

private theorem scan (text numbers id count) : ∀ h a i collector,
    Returns (fun out => Entries u d a → Entries u d out.2)
      (parser.signatures.Head.level_loop h text numbers a id count i collector) := by
  apply parser.signatures.Head.level_loop.fixpoint_induct text numbers id count
    (motive := fun loop => ∀ h a i collector,
      Returns (fun out => Entries u d a → Entries u d out.2) (loop h a i collector))
  · frame_admissible
  intro loop ih h a i collector out run ok
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact ok
  obtain ⟨x,read,run⟩ := returned run
  have valid := ok.pattern read
  obtain ⟨⟨_,mid,c⟩,adjust,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨next,_,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  apply ih next mid j c out run
  cases x
  case' Bind =>
    obtain ⟨collects,_,adjust⟩ := returned adjust
    cases collects
    case true =>
      obtain ⟨⟨_,_⟩,write,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      cases collector
      · cases Result.ok_injective write;exact ok
      obtain ⟨_,edit,write⟩ := returned write
      cases Result.ok_injective write
      exact ok.rebind edit valid
  all_goals cases Result.ok_injective adjust;exact ok

theorem level {h text numbers id k} (ok : Entries u d a)
    (run : parser.signatures.Head.level h text numbers a id = .ok (k,b)) : Entries u d b := by
  rw [parser.signatures.Head.level] at run
  obtain ⟨count,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact scan text numbers id count _ _ _ _ (k,b) run ok

abbrev Fields (tail : Type) := alloc.vec.Vec raw.Expr × alloc.vec.Vec (alloc.vec.Vec raw.Node) ×
  alloc.vec.Vec (alloc.vec.Vec raw.Link) × alloc.vec.Vec raw.Scope ×
  alloc.vec.Vec (alloc.vec.Vec raw.Pattern) × tail

private def repaired (u : Units) (d : raw.Document) (a : raw.Tree)
    (out : Fields (alloc.vec.Vec raw.Clauses × parser.signatures.Head)) : Prop :=
  Entries u d a → Entries u d
    ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2.1⟩

private def ordinary (u : Units) (d : raw.Document) (a : raw.Tree)
    (out : Fields (alloc.vec.Vec raw.Clauses)) : Prop :=
  Entries u d a → Entries u d
    ⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2⟩

private theorem levels (numbers text) : ∀ a h i,
    Returns (repaired u d a) (Parser.signature_loop0 a numbers text h i) := by
  apply Parser.signature_loop0.fixpoint_induct numbers text
    (motive := fun loop => ∀ a h i, Returns (repaired u d a) (loop a h i))
  · frame_admissible
  intro loop ih a h i out run ok
  dsimp only at run
  split at run
  · obtain ⟨⟨next,mid⟩,changeHead,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    exact ih mid next j out run (ok.level changeHead)
  cases Result.ok_injective run;exact ok

private theorem clear_meta : ∀ a i,
    Returns (ordinary u d a) (Parser.signature_loop1 a i) := by
  apply Parser.signature_loop1.fixpoint_induct
    (motive := fun loop => ∀ a i, Returns (ordinary u d a) (loop a i))
  · frame_admissible
  intro loop ih a i out run ok
  dsimp only at run
  split at run
  · obtain ⟨mid,repair,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    rw [remove_level_meta] at repair
    exact ih mid j out run (remove_meta i a _ mid repair ok)
  cases Result.ok_injective run;exact ok

end RustM4.ParserRoom.Entries

namespace RustM4.ParserRoom.Safe

open Aeneas.Std katlang_kernel RustM3 parser.signatures

theorem signature {w : Driver.SourceFile} {d : raw.Document} {p q : parser.Parser}
    {text root pos facts} (ok : Safe w d p)
    (run : Parser.signature p text root pos = .ok (facts,q)) : Safe w d q := by
  rw [Parser.signature] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨n,b,l,s,v,c,_⟩,walk,run⟩ := returned run
  have after : Entries w.text d ⟨n,b,l,s,v,c⟩ :=
    Entries.levels p.numbers text _ _ _ _ walk ok.entries
  obtain ⟨r,adjust,run⟩ := returned run
  have tape : SameTape w r := by
    split at adjust
    · exact ok.tape.error adjust
    split at adjust
    · exact ok.tape.error adjust
    cases Result.ok_injective adjust;exact ok.tape
  split at run
  · split at run
    · obtain ⟨_,err,run⟩ := returned run
      obtain ⟨⟨_,_,_,_,_,_⟩,repair,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨ok.numbers,tape.error err,Entries.clear_meta _ _ _ repair after,ok.frames⟩
    cases Result.ok_injective run
    exact ⟨ok.numbers,tape,after,ok.frames⟩
  cases Result.ok_injective run
  exact ⟨ok.numbers,tape,after,ok.frames⟩

end RustM4.ParserRoom.Safe
