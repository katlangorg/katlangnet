import Proofs.M4.ExtentEmpty

/-! A new scope receives an empty open destination and an
already allocated output. Declaring a name leaves both untouched. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open RustM2

variable {body : raw.Body} {braced : Bool}

private theorem bodies {v : Vec raw.Scope} (more : a.bodies.val.length ≤ v.val.length)
    (atSlot : ∀ s ∈ v.val, s.output.val < a.bundles.val.length ∨
      ∃ old ∈ a.bodies.val, old.output = s.output)
    (atOpen : ∀ s ∈ v.val, (s.opens.val < a.bundles.val.length ∧ s.opens.val ∉ ks ∧
      width a s.opens.val = 0) ∨ ∃ old ∈ a.bodies.val, old.opens = s.opens) :
    Change a ks {a with bodies := v} ks 0 0 := by
  refine ⟨⟨le_rfl,le_rfl,le_rfl⟩,?_⟩
  intro k ok
  refine ⟨k,⟨⟨ok.held.1,ok.held.2.1,?_⟩,?_,ok.terms,ok.widths,ok.links,ok.pending,?_⟩,?_⟩
  · intro l m
    rcases atOpen _ m with h | ⟨t,mt,eq⟩
    · exact ⟨h.1,h.2.1⟩
    rw [←eq];exact ok.held.2.2 _ mt
  · intro l m
    rcases atSlot _ m with h | ⟨t,mt,eq⟩
    · exact h
    rw [←eq];exact ok.rows _ mt
  · intro l m
    change width a l.opens.val + reserve a ks ≤ k
    rcases atOpen _ m with h | ⟨t,mt,eq⟩
    · rw [h.2.2,Nat.zero_add];exact ok.pending
    rw [←eq];exact ok.opens _ mt
  simp only [stock]
  omega

theorem scope (call : raw.Tree.body a out braced = .ok (body,b))
    (ok : out.val < a.bundles.val.length) : Pays a b 0 1 := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨id,c⟩,first,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  intro ks
  have start := bundle first ks
  obtain ⟨_,pos,_,_,get,blank⟩ := Blocks.bundle first
  refine ⟨⟨start.nodes,start.bundles,start.links⟩,?_⟩
  intro k valid
  have miss : id.val ∉ ks := fun m => Nat.not_lt_of_ge pos.ge (valid.held.2.1 _ m)
  have last : Change c ks {c with bodies := v} ks 0 0 := by
    refine bodies (by simp [Host.pushedAny push]) ?_ ?_
    · intro l mem
      rw [Host.pushedAny push] at mem
      rcases List.mem_append.mp mem with prior | h
      · exact .inr ⟨_,prior,rfl⟩
      cases List.mem_singleton.mp h
      exact .inl (ok.trans_le start.bundles)
    intro l mem
    rw [Host.pushedAny push] at mem
    rcases List.mem_append.mp mem with prior | h
    · exact .inr ⟨_,prior,rfl⟩
    cases List.mem_singleton.mp h
    exact .inl ⟨next_bundle first,miss,by simp [width,get,blank]⟩
  exact (start.trans (last.less (k := 1) (l := 1) le_rfl)).apply valid

theorem declare {d} (call : raw.Tree.declare a body d = .ok b) : Stable a b := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice body = .ok (a.bodies.val[body.val]?,a.bodies.slice.set_opt body) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases get : a.bodies.val[body.val]? with
  | none => simp [get] at call
  | some t =>
    rw [get] at call
    obtain ⟨v,_,call⟩ := returned call
    cases Result.ok_injective call
    change Stable a {a with bodies := write a.bodies body {t with declarations := v}}
    intro ks
    refine bodies (by simp [write_val]) ?_ ?_
    · exact slot_update (fun s m => .inr ⟨s,m,rfl⟩) (.inr ⟨t,List.mem_of_getElem? get,rfl⟩)
    exact slot_update (fun s m => .inr ⟨s,m,rfl⟩) (.inr ⟨t,List.mem_of_getElem? get,rfl⟩)

end RustM4.ParserRoom.Extent
