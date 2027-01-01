import Proofs.M4.SourceSheetMovesBodies

/-! Written positions on the two levels of a worksheet. The declaration
does not contribute an assignment row. Settlement preserves all the
positions used by the detector. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

variable {o : Opening} {s : Settled o} {id : graph.Instance} {x : graph.Algorithm}

theorem way (o : Opening) :
    Route o.l.program (Cast.key o.c 0#usize) o.x o.row o.c := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  exact load.scene.route (by intro _ eq; rw [eq]; rfl)

theorem body_valid (o : Opening) {x} (get : o.l.program.bodies.val[id.val]? = some x) :
    Host.Bounds.Body o.l.program o.l.program.bodies.val.length x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := o.input
  exact edges.entries x (List.mem_of_getElem? get)

def Loose (g : graph.Graph) (x : graph.Algorithm) :=
  ∀ m ∈ x.properties.val, ∀ q b, g.members.val[m.val]? = some q →
    g.bodies.val[q.body.val]? = some b → b.assignment = none

theorem top (o : Opening) : Single o.l.program 0#usize o.x o.row ∧ Loose o.l.program o.x := by
  have w := way o
  refine ⟨⟨w.body,body_valid o w.body,w.opens,w.output,tame_low w.tame⟩,?_⟩
  intro m hit q b read get
  rw [w.members] at hit
  cases eq : o.c with
  | none => simp [eq] at hit
  | some d =>
    simp [eq] at hit
    subst m
    obtain ⟨a,c,proc,_⟩ := w.inner d eq
    cases Option.some.inj (read.symm.trans a)
    cases Option.some.inj (get.symm.trans c)
    exact proc.whole

theorem inner {d : Cast} (at_ : o.c = some d) :
    Single o.l.program d.prop.body d.proc d.item ∧ Loose o.l.program d.proc := by
  obtain ⟨_,get,proc,tame,_⟩ := (way o).inner d at_
  exact ⟨⟨get,body_valid o get,proc.opens,proc.output,tame_low tame⟩,
    by simp [Loose,proc.members]⟩

open Ownership in
theorem written_single {rows} (one : Single b id x n) (loose : Loose b x)
    (wr : Ownership.Written b id rows) : rows = [⟨n,id,.Output 0#usize⟩] := by
  obtain ⟨a,ns,j,left,right,get,out,weave,tail,rfl⟩ := wr
  cases Option.some.inj (get.symm.trans one.read)
  cases same_row (g := b) (r := x.output) (xs := ns) out one.out
  have none_ : ∀ {ms i j rs}, Woven b id [n] ms i j rs →
      (∀ m ∈ ms, ∀ p y, b.members.val[m.val]? = some p →
        b.bodies.val[p.body.val]? = some y → y.assignment = none) → i = j ∧ rs = [] := by
    intro ms i j rs run
    induction run with
    | nil => exact fun _ => ⟨rfl,rfl⟩
    | skip _ _ _ _ ih => exact fun h => ih fun m hit => h m (List.mem_cons_of_mem _ hit)
    | holder member body before _ _ _ _ =>
      intro h
      simp [beforeAssignment,h _ List.mem_cons_self _ _ member body] at before
  obtain ⟨eq,rfl⟩ := none_ weave loose
  subst j
  have last : ∀ {i rs}, Consecutive id i [n] rs → i = 0 →
      rs = [⟨n,id,.Output 0#usize⟩] := by
    intro i rs pass
    cases pass with
    | @next k _ _ _ next =>
      have empty : ∀ {i rs}, Consecutive id i [] rs → rs = [] := by
        intro i rs t; cases t; rfl
      rw [empty next]
      intro zero
      rw [show k = 0#usize from UScalar.eq_of_val_eq zero]
  exact last tail rfl

structure Level (s : Settled o) (id : graph.Instance) (x : graph.Algorithm) (n : graph.Node)
    (l : scope.Level) : Prop where
  one : Single o.l.program id x n
  get : s.u.levels.val[id.val]? = some l
  written : l.written.val = [⟨n,id,.Output 0#usize⟩]
  once : l.occurrences.val.Nodup
  tame : ∀ i ∈ l.occurrences.val, Tame o.l.program (Cast.key o.c 0#usize) i

theorem level (s : Settled o) (hit : id ∈ s.u.order.val)
    (body : Single o.l.program id x n ∧ Loose o.l.program x) : ∃ l, Level s id x n l := by
  have tracks := Ownership.Settlement.tracks s.settle
  rw [tracks.order] at hit
  have built := Configured.SourceScheduledRewriting.housed o.start.look.owners
  obtain ⟨l,get,_⟩ := built.taken id hit
  have written := written_single body.1 body.2 (built.rows id hit l get)
  have once := (Configured.SourceReachedSettlement.Marks.recorded o.start.look.owners).once l
    (List.mem_of_getElem? get)
  have eq := congrArg (fun ls => ls[id.val]?) tracks.levels
  simp only [List.getElem?_map,get,Option.map_some] at eq
  obtain ⟨v,read,same⟩ := Option.map_eq_some_iff.mp eq
  have wr := congrArg scope.Level.written same
  have oc := congrArg scope.Level.occurrences same
  change v.written = l.written at wr
  change v.occurrences = l.occurrences at oc
  exact ⟨v,body.1,read,by rw [wr,written],by rw [oc]; exact once,
    s.order.2.2.2.2.nodes v (List.mem_of_getElem? read)⟩

end RustM4.Sheet.SourceSheetMoves
