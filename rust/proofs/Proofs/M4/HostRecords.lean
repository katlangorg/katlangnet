import Proofs.M4.HostShape
import Proofs.M4.Host

/-! Every record of a built submission has the form of the builder. The
registration of the supplied levels keeps the records and adds one view
for each level. -/

namespace RustM4.Host.Shape

open Aeneas.Std katlang_kernel RustM2 Registration

variable {g t : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}

theorem operator {o : host.Operator} {k} (h : host.binary o = .ok k) :
    ∃ op, CoreView.Binary k op := by
  cases o <;> cases Result.ok_injective h
  exacts [⟨_,.add⟩,⟨_,.sub⟩,⟨_,.mul⟩,⟨_,.div⟩,⟨_,.pow⟩,⟨_,.idiv⟩,⟨_,.mod⟩,⟨_,.and⟩,⟨_,.or⟩,⟨_,.xor⟩]

theorem relation {o : host.Comparison} {k} (h : host.comparison o = .ok k) :
    ∃ op, CoreView.Compare k op := by
  cases o <;> cases Result.ok_injective h
  exacts [⟨_,.lt⟩,⟨_,.gt⟩,⟨_,.le⟩,⟨_,.ge⟩,⟨_,.eq⟩,⟨_,.ne⟩]

theorem steps {it xs out} {v : Vec graph.Link} (tail : Rest it xs)
    (h : host.term_loop it v = .ok out) (old : ∀ x ∈ v.val, Step x) : ∀ x ∈ out.val, Step x := by
  induction xs generalizing it v with
  | nil =>
    rw [host.term_loop,exhausted tail,bind_ok] at h
    cases Result.ok_injective h
    exact old
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.term_loop,get,bind_ok] at h
    obtain ⟨k,op,h⟩ := returned h
    obtain ⟨w,push,h⟩ := returned h
    refine ih rest h ?_
    intro y mem
    rw [pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact old y prev
    · exact relation op

/-- A written expression adds at most one chain of comparisons. -/
theorem termed {e : host.Expr} {y : graph.Term} (h : host.term g e = .ok (y,t)) :
    Term y ∧ t = {g with links := t.links} ∧
      ((∀ c ∈ g.links.val, ∀ x ∈ c.val, Step x) → ∀ c ∈ t.links.val, ∀ x ∈ c.val, Step x) := by
  cases e with
  | Binary op l r =>
    obtain ⟨k,op,h⟩ := returned h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨operator op,rfl,id⟩
  | Compare first links =>
    obtain ⟨_,iter,h⟩ := returned h
    obtain ⟨v,read,h⟩ := returned h
    obtain ⟨w,push,h⟩ := returned h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨trivial,rfl,?_⟩
    intro old c mem
    change c ∈ w.val at mem
    rw [pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact old c prev
    · simp only [core.slice.Slice.iter] at iter
      cases Result.ok_injective iter
      exact steps (rest_start _) read (by simp)
  | Negate n =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨⟨_,.neg⟩,rfl,id⟩
  | Not n =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨⟨_,.logical⟩,rfl,id⟩
  | Text n =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl,rfl,id⟩
  | _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨trivial,rfl,id⟩

/-- Every record has the form that the builder writes. -/
structure Shaped (s : host.Submission) : Prop where
  terms : ∀ v ∈ s.arena.nodes.val, Term v.term
  links : ∀ c ∈ s.arena.links.val, ∀ x ∈ c.val, Step x
  full : ∀ ps ∈ s.arena.patterns.val, ∀ p ∈ ps.val, Full p
  bodies : ∀ b ∈ s.arena.bodies.val, Body s.invalid b
  levels : ∀ x ∈ s.parents.val, ∃ v, s.arena.patterns.val[x.2.val]? = some v ∧
    ∀ p ∈ v.val, Simple p

/-- One more algorithm. -/
theorem Shaped.grow {s u : host.Submission} (h : Shaped s) (new : Grown s.arena u.arena i a)
    (body : Body u.invalid a) (flag : s.invalid = true → u.invalid = true)
    (same : u.parents = s.parents) : Shaped u := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [new.nodes]; exact h.terms
  · rw [new.links]; exact h.links
  · rw [new.patterns]; exact h.full
  · intro b mem
    rw [new.last.sto,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact (h.bodies b prev).weaken flag
    · exact body
  · rw [same,new.patterns]; exact h.levels

theorem Shaped.level {s u : host.Submission} {l names k} (h : Shaped s)
    (run : host.Submission.level_with_parameters s l names = .ok (k,u)) : Shaped u := by
  rw [host.Submission.level_with_parameters] at run
  obtain ⟨_,iter,run⟩ := returned run
  obtain ⟨ps,read,run⟩ := returned run
  obtain ⟨⟨id,g⟩,sig,run⟩ := returned run
  obtain ⟨w,push,run⟩ := returned run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at iter
  cases Result.ok_injective iter
  obtain ⟨v,frame,atId,more',all⟩ := signed sig
  have simple := every Alike.simple all (listed (rest_start _) read (by simp))
  have nodes := congrArg graph.Graph.nodes frame
  have links := congrArg graph.Graph.links frame
  have bodies := congrArg graph.Graph.bodies frame
  change g.nodes = s.arena.nodes at nodes
  change g.links = s.arena.links at links
  change g.bodies = s.arena.bodies at bodies
  refine ⟨?_,?_,?_,?_,?_⟩
  · change ∀ v ∈ g.nodes.val, _
    rw [nodes]; exact h.terms
  · change ∀ c ∈ g.links.val, _
    rw [links]; exact h.links
  · intro ps mem
    change ps ∈ g.patterns.val at mem
    rw [more',List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact h.full ps prev
    · intro p mem b eq
      obtain ⟨c,kind,hole,_⟩ := simple p mem
      rw [kind] at eq
      cases eq
      exact hole
  · change ∀ b ∈ g.bodies.val, _
    rw [bodies]; exact h.bodies
  · intro x mem
    change x ∈ w.val at mem
    change ∃ v, g.patterns.val[x.2.val]? = some v ∧ _
    rw [pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · obtain ⟨v,get,ok⟩ := h.levels x prev
      refine ⟨v,?_,ok⟩
      rw [more',List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]
      exact get
    · exact ⟨v,by simp [more',atId],simple⟩

theorem shaped {s levels} (built : Built s levels) : Shaped s := by
  induction built with
  | start h =>
    rw [host.submission,graph.Graph.empty] at h
    obtain ⟨g,empty,h⟩ := returned h
    obtain ⟨_,_,empty⟩ := returned empty
    obtain ⟨_,_,empty⟩ := returned empty
    obtain ⟨_,first,empty⟩ := returned empty
    cases Result.ok_injective empty
    cases Result.ok_injective h
    refine ⟨by simp,by simp,?_,by simp,by simp⟩
    intro ps mem p inner
    rw [pushedAny first,List.mem_append,List.mem_singleton] at mem
    rcases mem with old|rfl
    · simp at old
    · simp at inner
  | «name» _ h prior =>
    rw [host.Submission.name] at h
    obtain ⟨⟨_,_⟩,_,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨prior.terms,prior.links,prior.full,prior.bodies,prior.levels⟩
  | @expr s levels e loc s' id _ h prior =>
    rw [host.Submission.expression] at h
    obtain ⟨⟨y,g⟩,read,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,put,h⟩ := returned h
    rw [graph.Graph.expression] at put
    obtain ⟨w,push,put⟩ := returned put
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective put)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨form,frame,chains⟩ := termed read
    have nodes := congrArg graph.Graph.nodes frame
    have patterns := congrArg graph.Graph.patterns frame
    have bodies := congrArg graph.Graph.bodies frame
    change g.nodes = s.arena.nodes at nodes
    change g.patterns = s.arena.patterns at patterns
    change g.bodies = s.arena.bodies at bodies
    refine ⟨?_,chains prior.links,?_,?_,?_⟩
    · intro v mem
      change v ∈ w.val at mem
      rw [pushedAny push,nodes,List.mem_append,List.mem_singleton] at mem
      rcases mem with prev|rfl
      · exact prior.terms v prev
      · exact form
    · change ∀ ps ∈ g.patterns.val, _
      rw [patterns]; exact prior.full
    · change ∀ b ∈ g.bodies.val, _
      rw [bodies]; exact prior.bodies
    · change ∀ x ∈ s.parents.val, ∃ v, g.patterns.val[x.2.val]? = some v ∧ _
      rw [patterns]; exact prior.levels
  | rows _ h prior =>
    rw [host.Submission.rows] at h
    obtain ⟨⟨_,_⟩,put,h⟩ := returned h
    rw [graph.Graph.bundle] at put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective put)
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨prior.terms,prior.links,prior.full,prior.bodies,prior.levels⟩
  | @patterns s levels ps s' id _ h prior =>
    rw [host.Submission.patterns] at h
    obtain ⟨_,iter,h⟩ := returned h
    obtain ⟨qs,read,h⟩ := returned h
    obtain ⟨⟨_,g⟩,sig,h⟩ := returned h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at iter
    cases Result.ok_injective iter
    obtain ⟨v,frame,_,more',all⟩ := signed sig
    have full := every Alike.full all (written (rest_start _) read (by simp))
    have nodes := congrArg graph.Graph.nodes frame
    have links := congrArg graph.Graph.links frame
    have bodies := congrArg graph.Graph.bodies frame
    change g.nodes = s.arena.nodes at nodes
    change g.links = s.arena.links at links
    change g.bodies = s.arena.bodies at bodies
    refine ⟨?_,?_,?_,?_,?_⟩
    · change ∀ v ∈ g.nodes.val, _
      rw [nodes]; exact prior.terms
    · change ∀ c ∈ g.links.val, _
      rw [links]; exact prior.links
    · intro ps mem
      change ps ∈ g.patterns.val at mem
      rw [more',List.mem_append,List.mem_singleton] at mem
      rcases mem with prev|rfl
      · exact prior.full ps prev
      · exact full
    · change ∀ b ∈ g.bodies.val, _
      rw [bodies]; exact prior.bodies
    · intro x mem
      obtain ⟨v,get,ok⟩ := prior.levels x mem
      refine ⟨v,?_,ok⟩
      change g.patterns.val[x.2.val]? = some v
      rw [more',List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]
      exact get
  | level _ h prior =>
    rw [host.Submission.level] at h
    obtain ⟨_,_,h⟩ := returned h
    exact prior.level h
  | named _ h prior => exact prior.level h
  | builtin _ h prior =>
    obtain ⟨a,new,body,flag,same⟩ := native h
    exact prior.grow new body (by rw [flag];exact id) same
  | algorithm _ h prior =>
    obtain ⟨a,new,body,flag,same⟩ := made h
    exact prior.grow new body flag same

/-! The registered graph. -/

/-- The graph that `submit` judges. `invalid` is the mark of the builder. -/
structure Sound (invalid : Bool) (g : graph.Graph) : Prop where
  terms : ∀ v ∈ g.nodes.val, Term v.term
  links : ∀ c ∈ g.links.val, ∀ x ∈ c.val, Step x
  full : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Full p
  bodies : ∀ b ∈ g.bodies.val, Body invalid b
  views : ∀ v ∈ g.levels.val, ∃ b ps, g.bodies.val[v.view.val]? = some b ∧ b.kind = .Written ∧
    b.output = 0#usize ∧ g.patterns.val[b.parameters.val]? = some ps ∧ ∀ p ∈ ps.val, Simple p

theorem Sound.packed {invalid : Bool} {x : Accesses} {ps : Parents} {b : Accesses}
    (h : Packed g x ps t b) (old : Sound invalid g)
    (levels : ∀ q ∈ ps, ∃ v, g.patterns.val[q.2.val]? = some v ∧ ∀ p ∈ v.val, Simple p) :
    Sound invalid t := by
  induction h with
  | nil => exact old
  | @more g a l qs u b rest t c add _ ih =>
    obtain ⟨k,j,ids,atK,atJ,entry,row,_,_⟩ := add.entry
    have nodes := congrArg graph.Graph.nodes add.frame
    have links := congrArg graph.Graph.links add.frame
    have patterns := congrArg graph.Graph.patterns add.frame
    change u.nodes = g.nodes at nodes
    change u.links = g.links at links
    change u.patterns = g.patterns at patterns
    refine ih ⟨?_,?_,?_,?_,?_⟩ ?_
    · rw [nodes]; exact old.terms
    · rw [links]; exact old.links
    · rw [patterns]; exact old.full
    · intro b mem
      rw [row,List.mem_append,List.mem_singleton] at mem
      rcases mem with prev|rfl
      · exact old.bodies b prev
      · exact ⟨rfl,rfl,trivial⟩
    · intro v mem
      rw [entry,List.mem_append,List.mem_singleton] at mem
      rcases mem with prev|rfl
      · obtain ⟨b,ps,get,kind,out,group,simple⟩ := old.views v prev
        refine ⟨b,ps,?_,kind,out,?_,simple⟩
        · rw [row,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]
          exact get
        · rw [patterns]; exact group
      · obtain ⟨ps,group,simple⟩ := levels _ List.mem_cons_self
        exact ⟨view g.next_identity l qs ids,ps,by simp [row,atJ],rfl,rfl,
          by rw [patterns];exact group,simple⟩
    · intro q mem
      rw [patterns]
      exact levels q (List.mem_cons_of_mem _ mem)

theorem sound {s levels} (built : Built s levels) {b : Accesses}
    (h : Packed s.arena s.access s.parents.val t b) : Sound s.invalid t := by
  have shape := shaped built
  have fresh : s.arena.levels.val = [] := built.valid.1
  exact Sound.packed h ⟨shape.terms,shape.links,shape.full,shape.bodies,by simp [fresh]⟩ shape.levels

end RustM4.Host.Shape
