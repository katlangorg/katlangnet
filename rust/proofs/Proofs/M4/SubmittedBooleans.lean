import Proofs.M4.SubmittedHistory
import Proofs.M4.SubmittedSpace

/-! Two uses of declaration 14 have different output rows. Every address
below comes from a constructor call, including the two references to bodies.
The requested booleans are not read back from the production graph. -/

namespace RustM4.Host.BooleanPair

open Aeneas.Std katlang_kernel RustM2 Input

def unitRow (n : graph.Node) : alloc.vec.Vec graph.Node :=
  .from [n] (by have := room;simp only [List.length_cons,List.length_nil];omega)

def blocks : alloc.vec.Vec graph.Node :=
  .from [2#usize,3#usize] (by have := room;simp only [List.length_cons,List.length_nil];omega)

def procedure (r : graph.Rows) : host.Algorithm :=
  ⟨14#usize,⟨none,0#usize,.new _⟩,.User 0#usize true r⟩

def body (r : graph.Rows) : graph.Algorithm :=
  payload (procedure r) (.new _) (.new _)

def requests : List Request :=
  [.expression (.Boolean true) none,.expression (.Boolean false) none,
   .rows (unitRow 0#usize),.rows (unitRow 1#usize),
   .algorithm (procedure 1#usize),.algorithm (procedure 2#usize),
   .expression (.Block 0#usize) none,.expression (.Block 1#usize) none,
   .rows blocks,.expression (.List 3#usize) none]

def nodes : List graph.Expression :=
  [⟨.Boolean true,none,none⟩,⟨.Boolean false,none,none⟩,
   ⟨.Block 0#usize,none,none⟩,⟨.Block 1#usize,none,none⟩,⟨.List 3#usize,none,none⟩]

def bundles : List (alloc.vec.Vec graph.Node) :=
  [.new _,unitRow 0#usize,unitRow 1#usize,blocks]

structure State (s : host.Submission) (ns : List graph.Expression)
    (rs : List (alloc.vec.Vec graph.Node)) (bs : List graph.Algorithm) : Prop where
  nodes : s.arena.nodes.val = ns
  rows : s.arena.rows.val = rs
  bodies : s.arena.bodies.val = bs
  members : s.arena.members.val = []
  links : s.arena.links.val = []
  patterns : s.arena.patterns.val = [.new _]
  parents : s.parents.val = []
  access : s.access.val = []
  valid : s.invalid = false

abbrev Holds (s : host.Submission) := State s nodes bundles [body 1#usize,body 2#usize]

variable {s t : host.Submission} {qs : List Request} {ids : List Usize} {id : Usize}
  {ns : List graph.Expression} {rs : List (alloc.vec.Vec graph.Node)} {bs : List graph.Algorithm}

private theorem expr {e : host.Expr} (old : State s ns rs bs)
    (changed : Preserved s (.expression e none) id t)
    (plain : ∀ a b, e ≠ .Compare a b) :
    State t (ns ++ [⟨written 0#usize e,none,none⟩]) rs bs := by
  obtain ⟨out,_,links,node⟩ := changed
  have empty : alloc.vec.Vec.len s.arena.links = 0#usize := by rw [eqval];simp [old.links]
  rw [empty,old.nodes] at node
  have keeps : t.arena.links = s.arena.links := by
    cases e <;> first | exact links | exact (plain _ _ rfl).elim
  rw [out,keeps]
  exact ⟨node,old.rows,old.bodies,old.members,old.links,old.patterns,old.parents,old.access,old.valid⟩

private theorem rows {xs} (old : State s ns rs bs) (changed : Preserved s (.rows xs) id t) :
    State t ns (rs ++ [xs]) bs := by
  obtain ⟨out,_,row⟩ := changed
  rw [old.rows] at row
  rw [out]
  exact ⟨old.nodes,row,old.bodies,old.members,old.links,old.patterns,old.parents,old.access,old.valid⟩

private theorem proc {r} (old : State s ns rs bs)
    (made : Preserved s (.algorithm (procedure r)) id t) :
    State t ns rs (bs ++ [body r]) := by
  change Input.Algorithm s t id (procedure r) at made
  obtain ⟨slots,arms,bodies,order,zero⟩ := made.body
  have len := congrArg List.length order
  have ids : slots = .new _ := by
    apply alloc.vec.Vec.ext
    simpa [procedure] using len
  have empty : arms = .new _ := by
    apply alloc.vec.Vec.ext
    simpa [branches,procedure] using zero
  have members := made.declarations
  have access := made.access
  simp [procedure,old.access,old.members] at members access
  rw [ids,empty,old.bodies] at bodies
  rw [made.outer,made.frame]
  exact ⟨old.nodes,old.rows,bodies,members,old.links,old.patterns,old.parents,access,old.valid⟩

private theorem split {q} (r : Record (qs ++ [q]) ids t) :
    ∃ ys u i, Record qs ys u ∧ Preserved u q i t := by
  generalize eq : qs ++ [q] = all at r
  cases r with
  | initial => simp at eq
  | @next prev used u x i _ recd kept =>
    have len : qs.length = prev.length := by simpa using congrArg List.length eq
    obtain ⟨a,b⟩ := List.append_inj eq len
    cases a
    cases List.singleton_inj.mp b
    exact ⟨_,_,_,recd,kept⟩

theorem preserves (record : Record requests ids s) : Holds s := by
  unfold requests at record
  obtain ⟨_,_,_,r9,e10⟩ := split (qs := [.expression (.Boolean true) none,.expression (.Boolean false) none,
    .rows (unitRow 0#usize),.rows (unitRow 1#usize),
    .algorithm (procedure 1#usize),.algorithm (procedure 2#usize),
    .expression (.Block 0#usize) none,.expression (.Block 1#usize) none,
    .rows blocks]) record
  obtain ⟨_,_,_,r8,e9⟩ := split (qs := [.expression (.Boolean true) none,.expression (.Boolean false) none,
    .rows (unitRow 0#usize),.rows (unitRow 1#usize),
    .algorithm (procedure 1#usize),.algorithm (procedure 2#usize),
    .expression (.Block 0#usize) none,.expression (.Block 1#usize) none]) r9
  obtain ⟨_,_,_,r7,e8⟩ := split (qs := [.expression (.Boolean true) none,.expression (.Boolean false) none,
    .rows (unitRow 0#usize),.rows (unitRow 1#usize),
    .algorithm (procedure 1#usize),.algorithm (procedure 2#usize),
    .expression (.Block 0#usize) none]) r8
  obtain ⟨_,_,_,r6,e7⟩ := split (qs := [.expression (.Boolean true) none,.expression (.Boolean false) none,
    .rows (unitRow 0#usize),.rows (unitRow 1#usize),
    .algorithm (procedure 1#usize),.algorithm (procedure 2#usize)]) r7
  obtain ⟨_,_,_,r5,e6⟩ := split (qs := [.expression (.Boolean true) none,.expression (.Boolean false) none,
    .rows (unitRow 0#usize),.rows (unitRow 1#usize),
    .algorithm (procedure 1#usize)]) r6
  obtain ⟨_,_,_,r4,e5⟩ := split (qs := [.expression (.Boolean true) none,.expression (.Boolean false) none,
    .rows (unitRow 0#usize),.rows (unitRow 1#usize)]) r5
  obtain ⟨_,_,_,r3,e4⟩ := split (qs := [.expression (.Boolean true) none,.expression (.Boolean false) none,
    .rows (unitRow 0#usize)]) r4
  obtain ⟨_,_,_,r2,e3⟩ := split (qs := [.expression (.Boolean true) none,.expression (.Boolean false) none]) r3
  obtain ⟨_,_,_,r1,e2⟩ := split (qs := [.expression (.Boolean true) none]) r2
  obtain ⟨_,start,_,r0,e1⟩ := split (qs := []) r1
  have init : State start [] [.new _] [] := by
    generalize empty : ([] : List Request) = qs at r0
    cases r0 with
    | initial b => exact ⟨b.nodes,b.rows,b.declarations,b.members,b.links,b.patterns,b.parents,b.access,b.valid⟩
    | next => simp at empty
  have left := expr init e1 (by simp)
  have both := expr left e2 (by simp)
  have arms := proc (proc (rows (rows both e3) e4) e5) e6
  have groups := expr (expr arms e7 (by simp)) e8 (by simp)
  exact expr (rows groups e9) e10 (by simp)

theorem fits : Room requests ∧ FitsKeys requests := by
  have enough := RustM2.room
  constructor
  · simp [Room,size,requests,charge,unitRow,blocks,procedure]
    omega
  · simp [FitsKeys,requests,FitsRequest,procedure,FitsLevel]

end RustM4.Host.BooleanPair
