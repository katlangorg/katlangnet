import Proofs.M4.ParserRoom
import Proofs.WholeSource

/-! Initial lowering offsets and lexical records for the whole raw
document, including arena entries discarded by syntax recovery. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 Lowering

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    {g : graph.Graph}

def FiniteTape (d : raw.Document) : Prop :=
  ∀ m ∈ d.numbers.val, Representable m.coefficient.val m.quantum.val

theorem program (w : Driver.SourceFile) : Driver.Program w :=
    Driver.programOf (Driver.allRows (fun u i ready =>
      Driver.handleRows ⟨ready.slots,Driver.allNamed ready.slots (Driver.joinClause ready.slots),
        Driver.assignmentLines ready.slots,Driver.openLines u i ready.expressions⟩) w 0).rows

theorem finite (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d) :
    FiniteTape d := by
  obtain ⟨s,m,ds,start,boot⟩ := Grammar.beginFile le cap profile
  let w : Driver.SourceFile := ⟨t,cap,profile,s,m,ds,start⟩
  obtain ⟨_,doc,complete,_,_,numbers,_⟩ := Driver.document w (program w)
  cases Result.ok_injective ((boot.trans complete).symm.trans read)
  unfold FiniteTape
  rw [numbers]
  exact start.numbers

/-- Only rows and pattern lists are shifted by one. -/
structure Base (g : graph.Graph) : Prop where
  names : g.names.words.val.length = 0
  nodes : g.nodes.val.length = 0
  rows : g.rows.val.length = 1
  links : g.links.val.length = 0
  patterns : g.patterns.val.length = 1
  bodies : g.bodies.val.length = 0
  identities : g.next_identity.val = 0
  members : g.members.val.length = 0

theorem offsets (empty : graph.Graph.empty = .ok g) : Base g := by
  obtain ⟨_,init,_,_,_,_,_,rows,patterns⟩ := Lowering.start
  cases Result.ok_injective (init.symm.trans empty)
  have length {α : Type} {v : List (alloc.vec.Vec α)} (read : v.map (·.val) = [[]]) :
      v.length = 1 := by simpa using congrArg List.length read
  have r := length rows
  have p := length patterns
  rw [graph.Graph.empty] at init
  obtain ⟨n,table,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  obtain ⟨_,_,init⟩ := returned init
  cases Result.ok_injective init
  rw [graph.Names.new] at table
  obtain ⟨_,_,table⟩ := returned table
  cases Result.ok_injective table
  exact ⟨rfl,rfl,r,rfl,p,rfl,rfl,rfl⟩

def numeral (d : raw.Document) (i : lexer.NumberId) : Prop := i.val < d.numbers.val.length

def Argument (t : Units) (d : raw.Document) : raw.Form → Prop
  | .Number i => numeral d i
  | .Resolve s | .Text s _ => Words.Within t s
  | .Select _ i | .Call _ i | .Capture i | .List i => i.val < Usize.max
  | .Dot _ s args _ => Words.Within t s ∧ ∀ i, args = some i → i.val < Usize.max
  | _ => True

def Head (t : Units) (d : raw.Document) : raw.Pattern → Prop
  | .Number i _ _ => numeral d i
  | .Text s _ => Words.Within t s
  | .Bind b => Words.Within t b.name
  | .List i _ | .Sequence i _ => i.val < Usize.max
  | _ => True

private theorem index {i : lexer.NumberId} (tape : FiniteTape d) :
    (∃ m, d.numbers.val[i.val]? = some m ∧ Representable m.coefficient.val m.quantum.val) ↔
      numeral d i := by
  constructor
  · rintro ⟨_,hit,_⟩
    exact (List.getElem?_eq_some_iff.mp hit).choose
  intro valid
  exact ⟨_,List.getElem?_eq_getElem valid,tape _ (List.getElem_mem valid)⟩

private theorem zero (i : Usize) : 0 + i.val ≤ Usize.max := by
  simp [Usize.max,Usize.numBits]
  exact Nat.le_sub_one_of_lt i.hBounds

private theorem shifted (i : Usize) : 1 + i.val ≤ Usize.max ↔ i.val < Usize.max := by omega

private theorem form (b : Base g) (tape : FiniteTape d) (x : raw.Form) :
    Lowering.Fits (baseOf 0#usize g) t d x ↔ Argument t d x := by
  cases x <;> simp only [Lowering.Fits,Argument,Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,
    b.nodes,b.bodies,b.links,b.rows,zero,shifted,true_and,and_true,index tape]

private theorem pattern (b : Base g) (tape : FiniteTape d) (x : raw.Pattern) :
    Heads.Present (baseOf 0#usize g) t d x ↔ Head t d x := by
  cases x <;> simp only [Heads.Present,Head,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,b.patterns,shifted,index tape]

structure Tables (t : Units) (d : raw.Document) : Prop where
  reserve : 1 + (d.tree.nodes.val.length + headCount d + d.tree.bundles.val.length +
    d.tree.patterns.val.length + d.tree.bodies.val.length + total d.tree d.tree.bodies.val) ≤ Usize.max
  inputs : ∀ e ∈ d.tree.nodes.val, Argument t d e.form
  patterns : ∀ v ∈ d.tree.patterns.val, ∀ p ∈ v.val, Head t d p
  scopes : ∀ s ∈ d.tree.bodies.val, s.opens.val < Usize.max ∧ s.output.val < Usize.max

theorem storage (fresh : graph.Graph.empty = .ok g) (tape : FiniteTape d) :
    Budget 0#usize g t d ↔
      Tables t d ∧
      (∀ s ∈ d.tree.bodies.val, ∀ p ∈ s.declarations.val,
        ValidMember (baseOf 0#usize g) t d.tree d.tree.bodies.val.length p) ∧
      (touched (baseOf 0#usize g) d.tree d.tree.bodies.val).Nodup := by
  have b := offsets fresh
  constructor
  · intro budget
    have reserved := budget.reserve.rows
    have edges := budget.slots.edges
    have members := budget.members
    rw [b.rows] at reserved
    rw [b.bodies,Nat.zero_add] at members
    refine ⟨⟨reserved,fun e mem => (form b tape _).mp (budget.tables.forms e mem),
      fun v mem x hit => (pattern b tape _).mp (budget.tables.heads v mem x hit),?_⟩,
      members,budget.separate⟩
    simpa only [Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,b.rows,shifted] using edges
  rintro ⟨tables,members,one⟩
  have cap := tables.reserve
  have links := d.tree.links.property
  obtain ⟨names,nodes,rows,chains,patterns,bodies,first,props⟩ := b
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega,
    fun e mem => (form (offsets fresh) tape _).mpr (tables.inputs e mem),?_,?_,
    fun v mem x hit => (pattern (offsets fresh) tape _).mpr (tables.patterns v mem x hit)⟩,
    ⟨?_,by omega,?_⟩,?_,one,?_⟩
  · intro _ _ n _
    simpa only [Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,nodes] using zero n
  · intro _ _ x _
    simpa only [Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,nodes] using zero x.operand
  · simp only [baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    omega
  · simpa only [Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,rows,shifted] using tables.scopes
  · rwa [bodies,Nat.zero_add]
  constructor <;> omega

end RustM4.ParserRoom
