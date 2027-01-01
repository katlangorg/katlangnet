import Proofs.M4.SourceSheetMovesScratch

/-! Lowering allocates a shell for every raw scope, including the
argument enclosure. The call and that shell share one row address. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open Configured.SourceSettling (Placed)
open SourceImage.Discovery (Job)

variable {o : Opening} {s : Settled o} {q : Detected o} {d : Cast}

open Lowering

def SharedOutput (g : graph.Graph) (r : graph.Rows) :=
  ∃ (id : graph.Instance), ∃ x, g.bodies.val[id.val]? = some x ∧ x.output = r

private theorem shared_output {base : lower.Region} {doc : raw.Document}
    (shared : Scratch.Shared doc.tree) (linked : CoreView.Linked base o.t doc g)
    (zero : base.bodies.val = 0) (old : SourceImage.Preserved g o.l.program)
    {e f} (at_ : o.l.program.nodes.val[o.row.val]? = some e) (call : e.term = .Call f r) :
    SharedOutput o.l.program r := by
  obtain ⟨body,n,root,⟨list,get,one⟩,i,x,v,c,slot,node,form⟩ := shared
  obtain ⟨_,shells⟩ := linked.shells
  obtain ⟨a,hit,⟨_,_,output⟩,_⟩ := shells _ _ root
  rw [zero,Nat.zero_add] at hit
  cases Option.some.inj ((old.2.2.1 _ _ hit).symm.trans (way o).body)
  obtain ⟨ys,here,each⟩ := linked.tables.rows _ _ get
  have eq := same_row (way o).output (xs := [o.row]) (ys := ys.val)
    ⟨ys,by rw [show o.x.output.val = _ from output]; exact old.2.2.2.2.1 _ _ here,rfl⟩
  rw [one,←eq] at each
  cases each
  rename_i edge _
  obtain ⟨z,read,term,_⟩ := linked.tables.nodes _ _ node
  rw [←show o.row.val = _ from edge] at read
  cases Option.some.inj ((old.1 _ _ read).symm.trans at_)
  rw [form,call] at term
  cases term with
  | call _ args =>
    obtain ⟨y,hit,⟨_,_,target⟩,_⟩ := shells _ _ slot
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    have le := low.le.trans g.bodies.property
    exact ⟨Usize.ofNatCore (base.bodies.val+i) (by scalar_tac),y,old.2.2.1 _ _ hit,
      UScalar.eq_of_val_eq (target.trans args.symm)⟩

theorem invocation (hd : o.c = some d) :
    ∃ a, o.p.worksheet = .Application a ∧ Clause o.t o.l.program 0#usize o.row d a := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have scene := load.scene
  rw [hd] at scene
  generalize o.p.worksheet = w at scene ⊢
  cases scene with
  | call _ _ clause => exact ⟨_,rfl,clause⟩

theorem scratch_output (hd : o.c = some d) : SharedOutput o.l.program d.args := by
  obtain ⟨app,kind,clause⟩ := invocation hd
  obtain ⟨e,get,call,_⟩ := clause.call.row
  obtain ⟨doc,read,acquire,_⟩ := o.entry.acquired
  have shared : Scratch.Shared doc.tree := by
    have input := o.entry.input
    generalize o.p = p at kind input
    obtain ⟨w,issue⟩ := p
    change w = _ at kind
    subst w
    exact Scratch.shared input read
  obtain ⟨_,b,parse,base,budget,_⟩ := ParserRoom.Meter.parser_storage o.t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (parse.symm.trans read)
  obtain ⟨source,q,v,stage⟩ := SourceImage.initial base budget
    (SourceImage.sufficient (SourceImage.allocation_room read) blank_fits)
  obtain ⟨safe,limit⟩ := Configured.Absent.indexed stage blank_fits read (ParserRoom.Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,slot⟩ := Configured.Absent.loaded stage safe limit .Native ordinary
  cases Result.ok_injective (actual.symm.trans acquire)
  obtain ⟨_,first,_,_,empty,_⟩ := Lowering.start
  cases Result.ok_injective (first.symm.trans base)
  have room : v.bodies.val.length < Usize.max := by have := stage.ready.room.space.bodies; omega
  obtain ⟨_,_,push,_,later⟩ := Configured.recovery room
  cases (Prod.mk.inj (Result.ok_injective (push.symm.trans slot))).2
  obtain ⟨a,b,c,d,e',f,g,h⟩ := stage.ready.holds
  obtain ⟨i,j,k,n,o',p,q,r⟩ := later
  exact shared_output shared stage.linked (by simp [baseOf,empty])
    ⟨a.trans i,b.trans j,c.trans k,d.trans n,e'.trans o',f.trans p,g.trans q,r.trans h⟩ get call

end RustM4.Sheet.SourceSheetMoves
