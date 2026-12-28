import Proofs.M4.HostBuilder
import Proofs.M4.HostSlot
import Proofs.Frames
import Relations.M4.CoreView
import Relations.M4.HostRules

/-! What the public builder can store. Every record has a form that a
canonical tree can have. Only the numbers, the names and the kinds of the
patterns are free. -/

namespace RustM4.Host.Shape

open Aeneas.Std katlang_kernel RustM2 Registration

/-- A term that the builder writes. -/
def Term : graph.Term → Prop
  | .Text _ b => b = false
  | .Unary k _ => ∃ op, CoreView.Unary k op
  | .Binary k _ _ => ∃ op, CoreView.Binary k op
  | .Hole | .Grace .. => False
  | _ => True

def Step (x : graph.Link) : Prop := ∃ op, CoreView.Compare x.op op

/-- A binder that waits for no name. -/
def Full (p : graph.Pattern) : Prop := ∀ b, p.kind = .Bind b → b.hole = false

/-- A parameter of a supplied level. -/
def Simple (p : graph.Pattern) : Prop := ∃ b, p.kind = .Bind b ∧ b.hole = false ∧ b.mode = .Normal

def Kind (invalid : Bool) (a : graph.Algorithm) : graph.Definition → Prop
  | .Inferred | .Written | .Alias .. => True
  | .Branch => False
  | .Family => a.output = 0#usize ∧ (invalid = false → a.properties.val = [])
  | .Native _ => a.properties.val = [] ∧ a.parent = none ∧ a.opens = 0#usize ∧
      a.output = 0#usize ∧ a.parameters = 0#usize ∧ a.identity.val < 22

/-- An algorithm that the builder writes. A family with members of its own
makes the submission invalid. -/
structure Body (invalid : Bool) (a : graph.Algorithm) : Prop where
  «local» : a.module = none
  live : a.pending = false
  kind : Kind invalid a a.kind

theorem Body.weaken {b c : Bool} {a : graph.Algorithm} (h : Body b a) (le : b = true → c = true) :
    Body c a := by
  refine ⟨h.local,h.live,?_⟩
  have old := h.kind
  cases kind : a.kind <;> rw [kind] at old <;> try exact old
  refine ⟨old.1,fun no => old.2 ?_⟩
  cases b with
  | false => rfl
  | true => rw [le rfl] at no; cases no

/-! The latest algorithm. -/

/-- The graph `t` is `g` with the algorithm `a` after its last one. -/
structure Grown (g t : graph.Graph) (i : graph.Instance) (a : graph.Algorithm) : Prop where
  last : Last t g.bodies.val i a
  nodes : t.nodes = g.nodes
  links : t.links = g.links
  patterns : t.patterns = g.patterns
  rows : t.rows = g.rows

variable {g t u : graph.Graph} {i : graph.Instance} {a b : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

theorem grown {k : graph.Definition} (h : graph.Graph.slot g k = .ok (i,t)) :
    Grown g t i (Lowering.unused g.next_identity k) := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at h
  obtain ⟨v,push,h⟩ := returned h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨⟨rfl,pushedAny push⟩,rfl,rfl,rfl,rfl⟩

theorem Grown.edit (h : Grown g t i a) (run : graph.Graph.edit t i = .ok (b,back)) :
    b = a ∧ ∀ x, Grown g (back x) i x := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans (Lowering.edit h.last.get)))
  exact ⟨rfl,fun x => ⟨h.last.put x,h.nodes,h.links,h.patterns,h.rows⟩⟩

theorem Grown.declare {p : graph.Property} {m : graph.Member} (h : Grown g t i a)
    (owner : p.owner = i) (run : graph.Graph.declare t p = .ok (m,u)) :
    ∃ v, Grown g u i {a with properties := v} := by
  rw [graph.Graph.declare] at run
  obtain ⟨z,_,run⟩ := returned run
  obtain ⟨⟨b,back⟩,edit,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have same : Grown g {t with members := z} i a :=
    ⟨⟨h.last.id,h.last.sto⟩,h.nodes,h.links,h.patterns,h.rows⟩
  rw [owner] at edit
  obtain ⟨rfl,next⟩ := same.edit edit
  exact ⟨v,next _⟩

theorem Grown.declares {it ds acc after} (tail : Rest it ds) (h : Grown g t i a)
    (run : host.declare_loop it t acc i = .ok (u,after)) :
    ∃ v, Grown g u i {a with properties := v} ∧ (ds = [] → v = a.properties) := by
  induction ds generalizing it t acc a with
  | nil =>
    rw [host.declare_loop,exhausted tail,bind_ok] at run
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨a.properties,h,fun _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.declare_loop,get,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,add,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨v,next⟩ := h.declare rfl add
    obtain ⟨w,done,_⟩ := ih rest next run
    exact ⟨w,done,nofun⟩

theorem Grown.scope {l acc after} (h : Grown g t i a) (run : host.declare t acc i l = .ok (u,after)) :
    ∃ v, Grown g u i {a with opens := l.opens, parent := l.parent, properties := v} ∧
      (l.declarations.val = [] → v = a.properties) := by
  rw [host.declare] at run
  obtain ⟨⟨_,_⟩,opens,run⟩ := returned run
  obtain ⟨⟨_,_⟩,parent,run⟩ := returned run
  simp only [core.slice.Slice.iter,bind_ok] at run
  obtain ⟨rfl,one⟩ := h.edit opens
  obtain ⟨rfl,two⟩ := (one _).edit parent
  obtain ⟨v,done,empty⟩ := Grown.declares (rest_start _) (two _) run
  exact ⟨v,done,fun none' => empty (by simpa using none')⟩

theorem Grown.branches {it xs} (tail : Rest it xs) (h : Grown g t i a)
    (run : host.Submission.algorithm_loop it t i = .ok u) : ∃ v, Grown g u i {a with arms := v} := by
  induction xs generalizing it t a with
  | nil =>
    rw [host.Submission.algorithm_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨a.arms,h⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.Submission.algorithm_loop,get,bind_ok] at run
    obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
    obtain ⟨v,_,run⟩ := returned run
    obtain ⟨rfl,next⟩ := h.edit edit
    obtain ⟨w,done⟩ := ih rest (next _) run
    exact ⟨w,done⟩

theorem made {s x b} (h : host.Submission.algorithm s x = .ok (i,b)) :
    ∃ a, Grown s.arena b.arena i a ∧ Body b.invalid a ∧ (s.invalid = true → b.invalid = true) ∧
      b.parents = s.parents := by
  rw [host.Submission.algorithm] at h
  obtain ⟨⟨body,kind⟩,chosen,h⟩ := returned h
  obtain ⟨⟨j,_⟩,add,h⟩ := returned h
  obtain ⟨⟨_,_⟩,e₁,h⟩ := returned h
  obtain ⟨⟨_,_⟩,e₂,h⟩ := returned h
  obtain ⟨rfl,one⟩ := (grown add).edit e₁
  obtain ⟨rfl,two⟩ := (one _).edit e₂
  have plain : kind = .Written ∨ kind = .Inferred := by
    cases eq : x.body with
    | User p e r =>
      rw [eq] at chosen
      obtain ⟨d,choice,rest⟩ := returned chosen
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
      cases e
      · exact .inr (Result.ok_injective choice).symm
      · exact .inl (Result.ok_injective choice).symm
    | Conditional | «Alias» =>
      rw [eq] at chosen
      exact .inl (Prod.mk.inj (Result.ok_injective chosen)).2.symm
  cases body with
  | User params explicit out =>
    dsimp only at h
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    obtain ⟨⟨_,_⟩,e₄,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl,three⟩ := (two _).edit e₃
    obtain ⟨rfl,four⟩ := (three _).edit e₄
    obtain ⟨v,done,_⟩ := (four _).scope decl
    refine ⟨_,done,⟨rfl,rfl,?_⟩,id,rfl⟩
    rcases plain with rfl|rfl <;> trivial
  | «Alias» target ref =>
    dsimp only at h
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl,three⟩ := (two _).edit e₃
    obtain ⟨v,done,_⟩ := (three _).scope decl
    exact ⟨_,done,⟨rfl,rfl,trivial⟩,id,rfl⟩
  | Conditional arms =>
    dsimp only at h
    obtain ⟨e,empty,h⟩ := returned h
    obtain ⟨⟨z,inv⟩,same,h⟩ := returned h
    obtain ⟨c,old,mod,wait,out,none₁,rfl⟩ : ∃ c, Grown s.arena z j c ∧ c.module = none ∧
        c.pending = false ∧ c.output = 0#usize ∧ c.properties = alloc.vec.Vec.new _ ∧
          inv = (if e then s.invalid else true) := by
      cases e <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective same) <;>
        exact ⟨_,two _,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨⟨_,_⟩,e₃,h⟩ := returned h
    simp only [core.slice.Slice.iter,bind_ok] at h
    obtain ⟨_,listed,h⟩ := returned h
    obtain ⟨⟨_,_⟩,decl,h⟩ := returned h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl,three⟩ := old.edit e₃
    obtain ⟨w,four⟩ := (three _).branches (rest_start _) listed
    obtain ⟨v,done,none'⟩ := four.scope decl
    refine ⟨_,done,⟨mod,wait,out,?_⟩,?_,rfl⟩
    · intro valid
      cases e with
      | false => cases valid
      | true =>
        have nothing : x.scope.declarations.val = [] := by
          simpa [alloc.vec.Vec.is_empty] using empty
        change v.val = []
        rw [none' nothing,none₁]
        rfl
    · intro bad
      cases e <;> simp [bad]

/-! The other operations. -/

theorem native {s x b} (h : host.Submission.builtin s x = .ok (i,b)) :
    ∃ a, Grown s.arena b.arena i a ∧ Body b.invalid a ∧ b.invalid = s.invalid ∧
      b.parents = s.parents := by
  unfold host.Submission.builtin at h
  obtain ⟨k,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,add,h⟩ := returned h
  obtain ⟨n,cast,h⟩ := returned h
  obtain ⟨j,conv,h⟩ := returned h
  obtain ⟨⟨_,_⟩,e₁,h⟩ := returned h
  obtain ⟨⟨_,_⟩,e₂,h⟩ := returned h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨rfl,one⟩ := (grown add).edit e₁
  obtain ⟨rfl,two⟩ := (one _).edit e₂
  have small : j.val < 22 := by
    cases Result.ok_injective cast
    cases Result.ok_injective conv
    rw [core.convert.num.FromUsizeU8.from_val_eq]
    cases x <;> decide
  exact ⟨_,two _,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,small⟩,rfl,rfl⟩

theorem written {it xs qs} {ps : Vec graph.Pattern} (tail : Rest it xs)
    (h : host.Submission.patterns_loop it ps = .ok qs) (old : ∀ p ∈ ps.val, Full p) :
    ∀ p ∈ qs.val, Full p := by
  induction xs generalizing it ps with
  | nil =>
    rw [host.Submission.patterns_loop,exhausted tail,bind_ok] at h
    cases Result.ok_injective h
    exact old
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.Submission.patterns_loop,get,bind_ok] at h
    obtain ⟨k,kind,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨v,push,h⟩ := returned h
    refine ih rest h ?_
    intro p mem
    rw [pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact old p prev
    intro b eq
    cases head : x.1 <;> rw [head] at kind <;> cases Result.ok_injective kind <;> cases eq
    rfl

theorem listed {it xs qs} {ps : Vec graph.Pattern} (tail : Rest it xs)
    (h : host.Submission.level_with_parameters_loop it ps = .ok qs) (old : ∀ p ∈ ps.val, Simple p) :
    ∀ p ∈ qs.val, Simple p := by
  induction xs generalizing it ps with
  | nil =>
    rw [host.Submission.level_with_parameters_loop,exhausted tail,bind_ok] at h
    cases Result.ok_injective h
    exact old
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.Submission.level_with_parameters_loop,get,bind_ok] at h
    obtain ⟨k,kind,h⟩ := returned h
    obtain ⟨v,push,h⟩ := returned h
    refine ih rest h ?_
    intro p mem
    rw [pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|rfl
    · exact old p prev
    cases Result.ok_injective kind
    exact ⟨_,rfl,rfl,rfl⟩

/-- A stored group keeps the kinds of its patterns. Only the records of its
binders become final. -/
def Alike (p q : graph.Pattern) : Prop :=
  match p.kind with
  | .Bind b => ∃ r, q.kind = .Bind {b with record := r}
  | k => q.kind = k

theorem Alike.full {p q : graph.Pattern} (h : Alike p q) (old : Full p) : Full q := by
  intro b eq
  unfold Alike at h
  cases kind : p.kind <;> rw [kind] at h
  case Bind c =>
    obtain ⟨r,h⟩ := h
    rw [h] at eq
    cases eq
    exact old c kind
  all_goals
    dsimp only at h
    rw [h] at eq
    cases eq

theorem Alike.simple {p q : graph.Pattern} (h : Alike p q) (old : Simple p) : Simple q := by
  obtain ⟨b,kind,hole,mode⟩ := old
  rw [Alike,kind] at h
  obtain ⟨r,h⟩ := h
  exact ⟨_,h,hole,mode⟩

theorem fixed {v : Vec graph.Pattern} (id k : Usize) {q : graph.Pattern}
    (read : v.val[k.val]? = some q) :
    ∃ a, graph.Graph.signature_loop v id k =
      graph.Graph.signature_loop (RustM3.write v k a) id (RustM3.Layout.inc k) ∧ Alike q a := by
  rw [graph.Graph.signature_loop]
  have changeAt : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice k =
      .ok (v.val[k.val]?,v.slice.set_opt k) := RustM3.update _ _
  simp only [lift,alloc.vec.Vec.deref_mut,changeAt,read,bind_ok,uncurry_apply_pair]
  cases kind : q.kind
  case Bind b =>
    cases slot : b.record <;>
      simp only [slot,bind_ok,ite_true,Bool.false_eq_true,ite_false] <;>
      refine ⟨{q with kind := _},rfl,?_⟩ <;> rw [Alike,kind]
    · exact ⟨_,rfl⟩
    all_goals exact ⟨b.record,rfl⟩
  all_goals
    simp only [bind_ok]
    refine ⟨{q with kind := _},rfl,?_⟩
    rw [Alike,kind]

theorem settled (id : Usize) (rest : List graph.Pattern) : ∀ {v w : Vec graph.Pattern} {k : Usize}
    (before : List graph.Pattern), v.val = before ++ rest → k.val = before.length →
      graph.Graph.signature_loop v id k = .ok w →
        ∃ tail, w.val = before ++ tail ∧ List.Forall₂ Alike rest tail := by
  induction rest with
  | nil =>
    intro v w k before shape pos run
    have last : v.val[k.val]? = none := by simp [shape,pos]
    have changeAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice k =
        .ok (v.val[k.val]?,v.slice.set_opt k) := RustM3.update _ _
    rw [graph.Graph.signature_loop] at run
    simp only [lift,alloc.vec.Vec.deref_mut,changeAt,last,bind_ok,uncurry_apply_pair] at run
    cases Result.ok_injective run
    exact ⟨[],by rw [RustM3.Slots.untouched,shape],.nil⟩
  | cons q qs ih =>
    intro v w k before shape pos run
    have read : v.val[k.val]? = some q := by simp [shape,pos]
    have more := (List.getElem?_eq_some_iff.mp read).choose.trans_le v.property
    obtain ⟨a,get,alike⟩ := fixed id k read
    have next := RustM3.Layout.inc_val k more
    have changed : (RustM3.write v k a).val = (before ++ [a]) ++ qs := by
      rw [RustM3.write_val,shape,pos,List.set_append_right _ _ le_rfl]
      simp
    rw [get] at run
    obtain ⟨tail,eq,all⟩ := ih _ changed (by simp [next,pos]) run
    exact ⟨a::tail,by simpa using eq,.cons alike all⟩

theorem signed {ps : Vec graph.Pattern} {id : graph.Patterns}
    (h : graph.Graph.signature g ps = .ok (id,t)) :
    ∃ v, t = {g with patterns := t.patterns} ∧ id.val = g.patterns.val.length ∧
      t.patterns.val = g.patterns.val ++ [v] ∧ List.Forall₂ Alike ps.val v.val := by
  rw [graph.Graph.signature] at h
  obtain ⟨v,run,h⟩ := returned h
  obtain ⟨_,push,h⟩ := returned h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨tail,eq,all⟩ := settled _ ps.val [] rfl rfl run
  exact ⟨v,rfl,rfl,pushedAny push,by rw [eq];exact all⟩

theorem every {P : graph.Pattern → Prop} (keep : ∀ {p q}, Alike p q → P p → P q)
    {ps qs : List graph.Pattern} (h : List.Forall₂ Alike ps qs) (old : ∀ p ∈ ps, P p) :
    ∀ q ∈ qs, P q := by
  induction h with
  | nil => simp
  | cons first _ ih =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact keep first (old _ List.mem_cons_self)
    · exact ih (fun p mem => old p (List.mem_cons_of_mem _ mem)) q mem

end RustM4.Host.Shape
