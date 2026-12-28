import Proofs.M4.HeadStorage
import Proofs.Frames

/-! No change in pattern shape is permitted at allocation. The binder
records of the immediate list acquire their final physical positions.
An out-of-range final access leaves the list unmodified. -/

namespace RustM4.Heads

open Aeneas.Std katlang_kernel RustM2 Words

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {p : raw.Pattern}
  {q : graph.Pattern} {x : graph.Names} {slot : graph.Record}

private theorem step {v : Vec graph.Pattern} (id i : Usize)
    (read : v.val[i.val]? = some q) (first : Corresponds r t d x .New p q) :
    ∃ a, graph.Graph.signature_loop v id i =
      graph.Graph.signature_loop (RustM3.write v i a) id (RustM3.Layout.inc i) ∧
        Corresponds r t d x (.Formal id i) p a := by
  rw [graph.Graph.signature_loop]
  have changeAt : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _
  simp [lift,alloc.vec.Vec.deref_mut,changeAt,read]
  cases p <;> simp only [Corresponds] at first ⊢
  case Bind b =>
    obtain ⟨n,spell,rfl⟩ := first
    refine ⟨_,?_,n,spell,rfl⟩
    simp [located,capture,RustM3.write,RustM3.Layout.inc]
  case Hole n =>
    obtain ⟨m,spell,rfl⟩ := first
    refine ⟨_,?_,m,spell,rfl⟩
    simp [located,capture,RustM3.write,RustM3.Layout.inc]
  case Number =>
    obtain ⟨m,u,found,valid,record,rfl⟩ := first
    refine ⟨_,?_,m,u,found,valid,record,rfl⟩
    simp [located,RustM3.write,RustM3.Layout.inc]
  case Text =>
    obtain ⟨n,spell,rfl⟩ := first
    refine ⟨_,?_,n,spell,rfl⟩
    simp [located,RustM3.write,RustM3.Layout.inc]
  case Boolean =>
    subst q
    refine ⟨_,?_,rfl⟩
    simp [located,RustM3.write,RustM3.Layout.inc]
  case List =>
    obtain ⟨j,eq,rfl⟩ := first
    refine ⟨_,?_,j,eq,rfl⟩
    simp [located,RustM3.write,RustM3.Layout.inc]
  case Sequence =>
    obtain ⟨j,eq,rfl⟩ := first
    refine ⟨_,?_,j,eq,rfl⟩
    simp [located,RustM3.write,RustM3.Layout.inc]

private theorem placed {ps qs}
    (items : List.Forall₂ (Corresponds r t d x .New) ps qs) (id : Usize)
    (v : Vec graph.Pattern) (before : List graph.Pattern) (i : Usize)
    (shape : v.val = before ++ qs) (pos : i.val = before.length) :
    ∃ w tail, graph.Graph.signature_loop v id i = .ok w ∧
      w.val = before ++ tail ∧ Placed r t d x id i.val ps tail := by
  induction items generalizing v before i with
  | nil =>
    have last : v.val[i.val]? = none := by simp [shape,pos]
    have changeAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice i =
        .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _
    refine ⟨v,[],?_,shape,.nil⟩
    rw [graph.Graph.signature_loop]
    simp [lift,alloc.vec.Vec.deref_mut,changeAt,last,RustM3.Slots.untouched]
  | @cons p q ps qs first _ ih =>
    have read : v.val[i.val]? = some q := by simp [shape,pos]
    have more := (List.getElem?_eq_some_iff.mp read).choose.trans_le v.property
    obtain ⟨a,get,record⟩ := step id i read first
    have next := RustM3.Layout.inc_val i more
    have changed : (RustM3.write v i a).val = (before ++ [a]) ++ qs := by
      rw [RustM3.write_val,shape,pos,List.set_append_right _ _ le_rfl]
      simp
    obtain ⟨w,tail,run,eq,rest⟩ := ih _ _ (RustM3.Layout.inc i) changed (by simp [next,pos])
    rw [next] at rest
    exact ⟨w,a::tail,get.trans run,by simpa using eq,.cons rfl record rest⟩

theorem register (g : graph.Graph) (v : Vec graph.Pattern) {ps}
    (items : List.Forall₂ (Corresponds r t d g.names .New) ps v.val)
    (room : g.patterns.val.length < Usize.max) :
    ∃ (id : graph.Patterns), ∃ w u, graph.Graph.signature g v = .ok (id,u) ∧
      id.val = g.patterns.val.length ∧
      u.patterns.val = g.patterns.val ++ [w] ∧
      u = {g with patterns := u.patterns} ∧ Placed r t d u.names id 0 ps w.val := by
  obtain ⟨w,tail,get,eq,ok⟩ := placed items (alloc.vec.Vec.len g.patterns) v [] 0#usize rfl rfl
  obtain ⟨a,add,value⟩ := RustM2.push g.patterns w room
  refine ⟨alloc.vec.Vec.len g.patterns,w,{g with patterns := a},?_,rfl,value,rfl,?_⟩
  · simp only [graph.Graph.signature,get,bind_ok,add]
  · change Placed r t d g.names _ 0 ps w.val
    rw [eq]
    exact ok

theorem oneList (g : graph.Graph) (ps : Slice raw.Pattern)
    (index : Indexed g.names)
    (room : g.names.words.val.length + ps.val.length ≤ Usize.max)
    (lists : g.patterns.val.length < Usize.max)
    (ready : ∀ a ∈ ps.val, Present r t d a) :
    ∃ (id : graph.Patterns), ∃ qs u, lower.Region.pattern_list r ps t d g = .ok u ∧
      Indexed u.names ∧ Embeds g.names u.names ∧
      u.names.words.val.length ≤ g.names.words.val.length + ps.val.length ∧
      id.val = g.patterns.val.length ∧ u.patterns.val = g.patterns.val ++ [qs] ∧
      u = {g with names := u.names, patterns := u.patterns} ∧
      Placed r t d u.names id 0 ps.val qs.val := by
  obtain ⟨x,v,qs,read,valid,e,size,eq,all⟩ := atoms (rest_start ps) g (alloc.vec.Vec.new _)
    index room (by simp) ready
  simp at eq
  rw [←eq] at all
  obtain ⟨id,w,u,save,pos,stored,same,done⟩ := register {g with names := x} v all lists
  have names : u.names = x := by rw [same]
  refine ⟨id,w,u,?_,by rwa [names],by rwa [names],by rwa [names],pos,stored,?_,done⟩
  · simp [lower.Region.pattern_list,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      read,save]
  · rw [names]
    exact same

end RustM4.Heads
