import Proofs.M4.SourceSheetResolutionBoundary
import Proofs.M4.SourceSheetExposure

/-! Recover the earlier dictionary and the body stamps from the
executed lowering. The declaration proof uses the raw
branch's body edge, even if its text equals another body's text. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {t : Text} {p : Parsed} {g : graph.Graph} {l : Loaded}
  {x : graph.Algorithm} {row : graph.Node} {c : Option Cast}
  {m : budget.Meter} {s r : Analysis}

open RustM3 Lowering

/-- Only indices that the worksheet can actually name. -/
def Separate (g : graph.Graph) : Prop :=
  ∀ i j x y, Lives g i → Lives g j → g.bodies.val[i.val]? = some x →
    g.bodies.val[j.val]? = some y → x.identity = y.identity → i = j

private theorem indices {d : raw.Document} {base : lower.Region} {i : raw.Body} {j : graph.Instance}
    {w} (linked : CoreView.Linked base t d g) (src : Fragment.Root d.tree i w)
    (pos : Edge base.bodies i j) :
    ∀ x, g.bodies.val[j.val]? = some x →
      ∀ m ∈ x.properties.val, ∀ y, g.members.val[m.val]? = some y →
        ∃ b : raw.Body, ∃ a, d.tree.bodies.val[b.val]? = some a ∧ Edge base.bodies b y.body := by
  intro x atRoot m mem y hit
  cases src with
  | literal scope _ =>
    obtain ⟨_,read,_,_,decls,_⟩ := scope
    have ms := linked.members _ _ read _ _ pos atRoot
    rw [decls] at ms
    generalize x.properties.val = xs at ms mem
    cases ms
    cases mem
  | call scope group _ =>
    obtain ⟨_,read,_,_,decls,_⟩ := scope
    have ms := linked.members _ _ read _ _ pos atRoot
    rw [decls] at ms
    obtain ⟨_,_,_,_,props,member,_,_,_,_,_,branch,edge,_⟩ := singleClause group ms
    rw [props,List.mem_singleton] at mem
    subst m
    cases Option.some.inj (hit.symm.trans member)
    obtain ⟨_,⟨_,get,_⟩,_⟩ := branch.row
    exact ⟨_,_,get,edge⟩

private theorem separate {d : raw.Document} {base : lower.Region} {i : raw.Body} {w}
    (linked : CoreView.Linked base t d g) (src : Fragment.Root d.tree i w)
    (pos : Edge base.bodies i 0#usize) (scene : Scene t g 0#usize x row c w)
    (keep : SourceImage.Preserved g l.program) : Separate l.program := by
  obtain ⟨first,bodies⟩ := linked.shells
  have top : ∃ a, d.tree.bodies.val[i.val]? = some a := by
    cases src with
    | literal scope _ | call scope _ _ => exact ⟨_,scope.choose_spec.1⟩
  have root : g.bodies.val[(0#usize : Usize).val]? = some x := by
    cases scene with
    | literal read | call read => exact read
  have located : ∀ j, Lives l.program j → ∃ b : raw.Body, ∃ a,
      d.tree.bodies.val[b.val]? = some a ∧ Edge base.bodies b j := by
    intro j live
    cases live with
    | root => exact ⟨i,_,top.choose_spec,pos⟩
    | @clause a m y read mem hit =>
      cases Option.some.inj (read.symm.trans (keep.2.2.1 _ _ root))
      have old : g.members.val[m.val]? = some y := by
        cases scene with
        | literal _ main => simp [main.members] at mem
        | call _ main clause =>
          rw [main.members,List.mem_singleton] at mem
          subst m
          cases Option.some.inj (hit.symm.trans (keep.2.1 _ _ clause.member))
          exact clause.member
      exact indices linked src pos x root m mem y old
  have numbered : ∀ j a, Lives l.program j → l.program.bodies.val[j.val]? = some a →
      a.identity.val + base.bodies.val = first + j.val := by
    intro j a live read
    obtain ⟨b,y,get,edge⟩ := located j live
    obtain ⟨v,at_,shell⟩ := bodies _ _ get
    rw [edge] at read
    cases Option.some.inj (read.symm.trans (keep.2.2.1 _ _ at_))
    rw [shell.2.1,edge]
    omega
  intro j k a b one two atA atB same
  have e := numbered j a one atA
  rw [same,numbered k b two atB] at e
  exact UScalar.eq_of_val_eq (Nat.add_left_cancel e.symm)

variable {a z : Analysis} {d : raw.Document} {b v : graph.Graph} {q : prelude.Prelude}

/-- A scene *before* installation. Its parameters and the use of a
formal are certified against the dictionary needed by `Presents`. -/
theorem original (path : Stages t p a d b g v q l z) (entry : Entered t p g l x row c) :
    ∃ y n k, Scene t g 0#usize y n k p.worksheet ∧
      Loads t p d g l y n k ∧ Separate l.program := by
  obtain ⟨_,read,_,load⟩ := entry.acquired
  cases Result.ok_injective (path.read.symm.trans read)
  obtain ⟨program,plan⟩ := load.plan
  have observed := path.image.2
  rw [entry.clean] at observed
  obtain ⟨errors,_,i,hit,form⟩ := observed
  cases Option.some.inj (hit.symm.trans (path.fields.2.1.symm.trans load.root))
  obtain ⟨_,first,index,_,empty,_⟩ := Lowering.start
  cases Result.ok_injective (path.stage.first.symm.trans first)
  obtain ⟨_,_,again,base,budget,_⟩ := ParserRoom.Meter.parser_storage t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (again.symm.trans path.read)
  cases Result.ok_injective (base.symm.trans path.stage.first)
  have pos : Edge (baseOf 0#usize b).bodies 0#usize 0#usize := by simp [Edge,baseOf,empty]
  obtain ⟨y,n,k,scene⟩ := Source.scene load.keys index budget path.stage.appended path.stage.linked
    path.read errors hit form pos plan
  exact ⟨y,n,k,scene,⟨load.root,scene.keep load.keep,load.plan,load.keys,load.keep,load.known,
    load.quiet,load.clean,load.blank,load.narrow⟩,separate path.stage.linked form pos scene load.keep⟩

/-- Numbering needs neither a later analysis nor a spelling premise
on the auxiliary graph. Use the actual parser and acquisition again. -/
theorem numbered (entry : Entered t p g l x row c) : Separate l.program := by
  obtain ⟨doc,read,call,load⟩ := entry.acquired
  obtain ⟨_,again,image⟩ := RustM3.Fragment.preservation t p entry.input
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,_,_,_,_,_,root,_⟩ := SourceImage.no_table_image read blank_fits call
  have observed := image.2
  rw [entry.clean] at observed
  obtain ⟨errors,_,i,hit,form⟩ := observed
  cases Option.some.inj (hit.symm.trans (root.symm.trans load.root))
  obtain ⟨program,plan⟩ := load.plan
  obtain ⟨_,b,parse,base,budget,_⟩ := ParserRoom.Meter.parser_storage t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (parse.symm.trans read)
  obtain ⟨source,q,v,stage⟩ := SourceImage.initial base budget
    (SourceImage.sufficient (SourceImage.allocation_room read) blank_fits)
  obtain ⟨safe,limit⟩ := Configured.Absent.indexed stage blank_fits read (ParserRoom.Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,slot⟩ := Configured.Absent.loaded stage safe limit .Native ordinary
  cases Result.ok_injective (actual.symm.trans call)
  obtain ⟨_,first,index,count,empty,_⟩ := Lowering.start
  cases Result.ok_injective (first.symm.trans base)
  obtain ⟨_,_,write,words,_⟩ := Lowering.append_keep index count budget
  cases (Prod.mk.inj (Result.ok_injective (write.symm.trans stage.appended))).2
  have pos : Edge (baseOf 0#usize b).bodies 0#usize 0#usize := by simp [Edge,baseOf,empty]
  obtain ⟨_,_,_,scene⟩ := Source.scene words.identifies index budget stage.appended stage.linked
    read errors hit form pos plan
  have room : v.bodies.val.length < Usize.max := by have := stage.ready.room.space.bodies; omega
  obtain ⟨_,_,push,_,later⟩ := Configured.recovery room
  cases (Prod.mk.inj (Result.ok_injective (push.symm.trans slot))).2
  obtain ⟨a,b,c,d,e,f,g,h⟩ := stage.ready.holds
  obtain ⟨i,j,k,n,o,p,q,r⟩ := later
  exact separate stage.linked form pos scene
    ⟨a.trans i,b.trans j,c.trans k,d.trans n,e.trans o,f.trans p,g.trans q,r.trans h⟩

end RustM4.Sheet.SourceSheetResolution
