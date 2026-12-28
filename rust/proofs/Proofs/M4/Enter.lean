import Proofs.M4.Registered

/-! Entering direct declarations, with the exact continuation of the
production loop. The head availability conditions are established from
the source data and the unclassified slots, not from a guessed group. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2 CoreView

structure Entered (r : lower.Region) (t : Slice U16) (tree : raw.Tree) (owner : graph.Instance)
    (p : raw.Declaration) (g h : graph.Graph) (ms : List graph.Member) (left : Nat) : Prop where
  growth : Added g h owner ms (writes r tree p) left
  members : Declarations r t tree h owner [p] ms
  step : ∀ (it j : Iter raw.Declaration),
    core.slice.iter.IteratorSliceIter.next it = .ok (some p,j) →
    lower.Region.members_loop it r owner t tree g = lower.Region.members_loop j r owner t tree h

variable {g : graph.Graph} {r : lower.Region} {t : Slice U16}
  {tree : raw.Tree} {owner : graph.Instance} {left : Nat}

theorem singleProperty {s} {id : raw.Body} {pub marker}
    (start : Prepared g (1+left)) (ownerAt : owner.val < g.bodies.val.length)
    (word : Words.Within t s) (body : r.bodies.val + id.val < g.bodies.val.length) :
    ∃ h ms, Entered r t tree owner (.Property s id pub marker) g h ms left := by
  obtain ⟨n,y,spell,ok⟩ := Words.part start.indexed
    (by have := start.space.words;omega) r word
  obtain ⟨i,get,edge⟩ := body_at r id (body.trans_le g.bodies.property).le
  let v := {g with names := y}
  let p : graph.Property := ⟨owner,n,some ⟨r.unit,s⟩,i,pub,Heads.At r marker⟩
  have count : Counted v := start.counted
  have room : v.members.val.length < Usize.max := by
    change g.members.val.length < _
    have := start.space.members
    omega
  have placed : p.owner.val < v.bodies.val.length := ownerAt
  obtain ⟨m,h,write,after⟩ := publish p placed count room
  obtain ⟨order,key⟩ := appended placed count room write
  have growth : Space h left := by
    have := ok.size
    obtain ⟨_,_,_,_,_,_,_⟩ := start.space
    obtain ⟨nodes,rows,patterns⟩ := after.tables
    constructor
    · rw [after.names]
      change y.words.val.length + left ≤ _
      omega
    · rw [nodes]
      change g.nodes.val.length + left ≤ _
      omega
    · rw [rows]
      change g.rows.val.length + left ≤ _
      omega
    · rw [patterns]
      change g.patterns.val.length + left ≤ _
      omega
    · rw [after.members,List.length_append,List.length_singleton]
      change g.members.val.length + 1 + left ≤ _
      omega
    · rw [after.length]
      change g.bodies.val.length + left ≤ _
      omega
    · rw [after.fresh]
      change g.next_identity.val + left ≤ _
      omega
  obtain ⟨ext,steady⟩ := renameTable (g := g) ok.old
  have first : h.members.val[m.val]? = some p := by simp [key,after.members]
  refine ⟨h,[m],⟨⟨by rw [after.names];exact ok.index,after.relation,growth⟩,
    ext.trans after.keeps,steady.trans after.steady,order⟩,?_,?_⟩
  · exact .cons (.property first (after.keeps.words _ _ ok.name) edge) .nil
  · intro it j next
    rw [lower.Region.members_loop,next,bind_ok]
    simp [spell,lower.Region.locate,get,Heads.atSite]
    rw [write,bind_ok]
    rfl

theorem groupProperty {i : raw.Group} {group : raw.Clauses} {head : raw.Clause} {cs}
    (start : Prepared g (1+left)) (ownerAt : owner.val < g.bodies.val.length)
    (lookup : tree.groups.val[i.val]? = some group) (front : group.branches.val = head::cs)
    (word : Words.Within t head.name) (one : group.grouping = .Ordinary → cs = [])
    (valid : Addresses r g.bodies.val.length group.branches.val)
    (unused' : Fresh g (targets r group.branches.val)) :
    ∃ h ms, Entered r t tree owner (.Clauses i) g h ms left := by
  have amount : extra group.grouping ≤ 1 := by cases group.grouping <;> simp [extra]
  have ok : Available r t g owner group head := by
    refine ⟨word,⟨cs,front⟩,?_,valid,ownerAt,start.indexed,start.counted,
      by have := start.space.words;omega,by have := start.space.members;omega,
      by have := start.space.bodies;omega,by have := start.space.identities;omega⟩
    intro hint
    have sole : group.branches.val = [head] := by rw [front,one hint]
    refine ⟨sole,?_⟩
    intro a read
    obtain ⟨b,seen,_,empty⟩ := unused' (r.bodies.val + head.body.val) (by simp [targets,sole])
    cases Option.some.inj (read.symm.trans seen)
    exact empty
  obtain ⟨h,run,final⟩ := family ok
  obtain ⟨m,n,id,a,order,prop,name',found,arms,classified⟩ := final.exactMember
  have capacity : Space h left := by
    have := final.bound
    have hb := final.size
    have hf := final.fresh
    have hm := final.members
    obtain ⟨_,_,_,_,_,_,_⟩ := start.space
    obtain ⟨nodes,rows,patterns⟩ := final.tables
    constructor
    · omega
    · rw [nodes];omega
    · rw [rows];omega
    · rw [patterns];omega
    · omega
    · omega
    · omega
  refine ⟨h,[m],⟨⟨final.words,final.counted,capacity⟩,final.retains,?_,order⟩,
    .cons (.group lookup front prop name' found arms classified) .nil,?_⟩
  · simp only [writes,lookup]
    exact final.steady
  · intro it j next
    rw [lower.Region.members_loop,next,bind_ok]
    simp [fetch,lookup,run]

end RustM4.Lowering
