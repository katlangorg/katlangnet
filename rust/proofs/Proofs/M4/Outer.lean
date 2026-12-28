import Relations.M4.Outer
import Proofs.M4.Unbound
import Proofs.M4.Levels

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {base math : graph.Algorithm}

structure Ambient (s : scope.Scopes) (g : graph.Graph) (p : prelude.Prelude)
    (base math : graph.Algorithm) : Prop where
  shape : ∃ u v, s.levels.val =
    ((List.replicate g.bodies.val.length vacant).set p.owner.val
      {putLevel vacant none .Prelude 0#usize with written := u}).set p.math.val
        {putLevel vacant (some p.owner) .Math 0#usize with written := v}
  names : namespaces g p base math s.properties
  noInput : s.captures.entries.val.length = 0
  inferred : s.inferred.entries.val = []
  length : s.indexed.val.length = g.patterns.val.length
  sites : s.sites.val = List.replicate g.nodes.val.length none
  order : s.order.val = []
  regions : s.regions.val = []
  directory : Directory g s
  tables : Tables s
  unused : s.unused.val = []
  width : s.properties.entries.val.length ≤ base.properties.val.length + math.properties.val.length

theorem Ambient.size (h : Ambient s g p base math) :
    s.levels.val.length = g.bodies.val.length := by
  obtain ⟨_,_,eq⟩ := h.shape
  simp [eq]

theorem Ambient.ranked (h : Ambient s g p base math) (data : Outer g p base math) :
    Ranked s (rankOf p) := by
  have bound := (List.getElem?_eq_some_iff.mp data.bindings.1).choose
  have moduleAt := (List.getElem?_eq_some_iff.mp data.module.1).choose
  obtain ⟨u,v,eq⟩ := h.shape
  constructor
  intro i l read parent up
  rw [h.size]
  by_cases isMath : p.math = i
  · subst i
    simp [eq,moduleAt] at read
    subst l
    simp [putLevel] at up
    subst parent
    exact ⟨bound,by simp [rankOf,data.separate]⟩
  have ne : p.math.val ≠ i.val := fun e => isMath (UScalar.eq_of_val_eq e)
  by_cases isOwner : p.owner = i
  · subst i
    simp [eq,ne,bound] at read
    subst l
    cases up
  have different : p.owner.val ≠ i.val := fun e => isOwner (UScalar.eq_of_val_eq e)
  have length := (List.getElem?_eq_some_iff.mp read).choose
  rw [h.size] at length
  simp [eq,ne,different,length] at read
  subst l
  cases up

theorem ambient (data : Outer g p base math) :
    ∃ seed initial first last,
      scope.Scopes.new = .ok seed ∧ scope.Scopes.extend seed g = .ok initial ∧
      scope.Scopes.register initial g p.owner none .Prelude 0#usize = .ok first ∧
      scope.Scopes.register first g p.math (some p.owner) .Math 0#usize = .ok last ∧
      Ambient last g p base math := by
  obtain ⟨seed,s,freshSeed,start,valid,directory,blank⟩ := unbound g
  obtain ⟨owner,rows,costs,holders,zero⟩ := data.bindings
  obtain ⟨moduleAt,output,counts,body,free⟩ := data.module
  have offset := (List.getElem?_eq_some_iff.mp moduleAt).choose
  have bounds : (0#usize).val < g.patterns.val.length := by
    obtain ⟨_,head,_⟩ := data.heads
    exact (List.getElem?_eq_some_iff.mp head).choose
  obtain ⟨first,v,run,levels,_,added,flags,good,index,len,width,inf,order,sites,regions,sameUnused,_⟩ :=
    register valid directory (blank.vacancy (List.getElem?_eq_some_iff.mp owner).choose) rfl
      owner rows holders (by simp [zero]) (by simp [blank.properties])
      data.heads (by simp [blank.binders]) (by simpa [blank.flags] using bounds) none .Prelude
  have distinct : p.owner.val ≠ p.math.val := fun eq => data.separate (UScalar.eq_of_val_eq eq)
  have unused : first.levels.val[p.math.val]? = some vacant := by
    simp [levels,distinct,blank.levels,offset]
  have capacity := data.space
  simp [blank.properties] at len
  obtain ⟨last,w,done,after,_,more,marked,fresh,aligned,limit,endWidth,inc,ord,loc,reg,un,_⟩ :=
    register index good unused rfl moduleAt output body (by simp [free]) (by omega)
      data.heads (by simp) (by simpa [flags,blank.flags] using bounds) (some p.owner) .Math
  refine ⟨seed,s,first,last,freshSeed,start,run,done,⟨v,w,by rw [after,levels,blank.levels]⟩,?_,?_,
    by rw [inc,inf,blank.promotions],by simp [marked,flags,blank.flags],
    by rw [loc,sites,blank.sites],by rw [ord,order,blank.order],by rw [reg,regions,blank.regions],
    fresh,aligned,by rw [un,sameUnused,blank.unused],by omega⟩
  · intro i n
    have old : Exact s.properties i n none := by simp [Exact,Entry,blank.properties]
    exact more i n _ (added i n none old)
  simp [blank.binders] at width
  simpa [width] using endWidth

end RustM4.Ownership
