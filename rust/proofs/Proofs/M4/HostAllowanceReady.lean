import Proofs.M4.HostRegionBalance

/-! A limit on a fitting graph cannot be charged to initialization.
Recover the exact starting state of the extracted stack loop and
the unused part of the graph bound on that state. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {root : Part} {s : admission.order.Order}
    {r : Regions.Store} {m clock : Meter} {d : Network} {keep : graph.Instance → Bool}
    {names : List graph.Name} {keys : List ContextKey} {places : List Place} {h k : Nat}

def Ready (g : graph.Graph) (root : Part) (s : admission.order.Order) (v : Validation) :=
  ∃ d keep names keys places height steps,
    World g d root s keep v.regions g.names.words.val.length ∧
    Live g keep v.regions v ∧
    s.after.val.length + 1 ≤ Usize.max ∧
    (∀ q r, ¬Visited v.visited q r) ∧
    Stack v.todo [.Enter ⟨root,0#usize,none,0#usize⟩] ∧
    Covers g d root keep names keys places height steps ∧
    Regions.Width v.regions names.length ∧
    Room v.clock (stackWork g d names.length height steps keys places) (stackStorage g steps keys places)

theorem Left.world (left : Left g root s r m d keep names keys places h k)
    (pass : admission.regions.Regions.new g s clock = .ok (r,m))
    (stock : Stocked g g.names.words.val.length) :
    World g d root s keep r g.names.words.val.length := by
  obtain ⟨xs,tour,one,_⟩ := left.sequence.visit
  have dup := (left.sequence.same xs tour).nodup_iff.mp one
  have marks := fun i => (left.covers.levels i).trans (left.survey.listed i).symm
  obtain ⟨_,_,call,_,record⟩ :=
    Regions.build left.table left.survey (surveyed_nodes left.table left.here left.survey) dup clock
  cases Result.ok_injective (pass.symm.trans call)
  exact ⟨left.table,left.here,left.survey,marks,stock,record.storage,
    fun q seen _ => record.exactly left.room.clean ((left.survey.reached q).mpr seen),
    Regions.reach left.table left.survey marks record left.room.clean⟩

theorem ready {stop : budget.Stop}
    (fits : FitsContexts g root) (order : admission.order.declarations g root = .ok s)
    (stock : Stocked g g.names.words.val.length)
    (trace : Measured g s root (.Limit stop)) :
    ∃ v t out, Ready g root s v ∧
      admission.validation.check_loop g s v = .ok (t,out) ∧ t.failure = some stop := by
  obtain ⟨_,_,_,_,m,_,_,_,_,t,out,_,_,make',pass,make,new,start,push,run,initial,
    paid,_,_,limit⟩ := trace
  obtain ⟨_,keep,_,_,_,_,_,left⟩ := remaining fits order initial pass
  obtain ⟨_,catalog,memo,unseen⟩ := Memo.fresh m
  cases Result.ok_injective (make'.symm.trans catalog)
  obtain ⟨ch,init,contexts,slots,aligned,len,blank'⟩ := blank
  have known : Known g keep ch.slots.val ch.known [] := by
    refine ⟨⟨aligned,?_,by simp,?_⟩,by simp⟩
    · simp [len]
    intro i j u
    constructor
    · intro hit
      exact (blank' i j hit).elim
    simp
  cases Result.ok_injective (make.symm.trans init)
  obtain ⟨_,heads,kept⟩ := Kept.fresh g
  cases Result.ok_injective (new.symm.trans heads)
  obtain ⟨_,emptyStack,empty⟩ := Stack.fresh Job
  cases Result.ok_injective (start.symm.trans emptyStack)
  obtain ⟨_,add,tasks⟩ := Stack.push empty (.Enter ⟨root,0#usize,none,0#usize⟩ : Job)
    (by have := RustM2.room; simp; omega)
  cases Result.ok_injective (push.symm.trans add)
  refine ⟨_,t,out,?_,run,(limit stop).mp rfl⟩
  exact ⟨_,_,_,_,_,_,_,left.world pass stock,
    ⟨contexts,by simp [slots],⟨[],known,by simp⟩,⟨[],kept⟩,memo,rfl,rfl,left.room.clean,paid⟩,
    deep left.table left.here left.survey left.sequence,unseen,tasks,left.covers,left.width,left.room⟩

end RustM4.HostRules.Allowance
