import Proofs.M4.FamilyBranches

/-! No caller-supplied branch order, name, visibility or choice of
slot. The property belongs to the declaring scope and the arms belong
to that property. Every untouched occurrence keeps its previous head. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

structure Available (r : lower.Region) (t : Slice U16) (g : graph.Graph)
    (owner : graph.Instance) (group : raw.Clauses) (head : raw.Clause) : Prop where
  whereAt : Words.Within t head.name
  first : ∃ cs, group.branches.val = head::cs
  ordinary : group.grouping = .Ordinary → group.branches.val = [head] ∧
    ∀ a, g.bodies.val[r.bodies.val + head.body.val]? = some a → a.arms.val = []
  addresses : Addresses r g.bodies.val.length group.branches.val
  hasOwner : owner.val < g.bodies.val.length
  words : Words.Indexed g.names
  counted : Counted g
  names : g.names.words.val.length < Usize.max
  members : g.members.val.length < Usize.max
  room : g.bodies.val.length + extra group.grouping ≤ Usize.max
  fresh : g.next_identity.val + extra group.grouping ≤ Usize.max

variable {r : lower.Region} {g : graph.Graph} {group : raw.Clauses}
  {t : Slice U16} {owner : graph.Instance} {head : raw.Clause}

theorem stage (ready : Available r t g owner group head) :
    ∃ id u, Staged r t g u owner group head id := by
  cases tag : group.grouping with
  | Ordinary =>
    obtain ⟨singleHead,empty⟩ := ready.ordinary tag
    exact single tag singleHead ready.counted ready.addresses empty
  | Conditional =>
    obtain ⟨_,front⟩ := ready.first
    exact clauses tag front ready.counted ready.addresses
      (by simpa [tag,extra] using ready.room) (by simpa [tag,extra] using ready.fresh)

structure Completed (r : lower.Region) (t : Slice U16) (g h : graph.Graph)
    (owner : graph.Instance) (group : raw.Clauses) (head : raw.Clause) : Prop where
  exactMember : ∃ (m : graph.Member) (n : graph.Name) (id : graph.Instance), ∃ a,
    Appends g h owner [m] ∧ h.members.val[m.val]? = some (named r owner group head n id) ∧
    Words.Spells h.names n (Words.SourceWord t head.name) ∧
    h.bodies.val[id.val]? = some a ∧ Arms r group id a ∧ Marked r h group
  retains : Retains g h
  steady : Unchanged g h (targets r group.branches.val)
  size : h.bodies.val.length = g.bodies.val.length + extra group.grouping
  fresh : h.next_identity.val = g.next_identity.val + extra group.grouping
  members : h.members.val.length = g.members.val.length + 1
  bound : h.names.words.val.length ≤ g.names.words.val.length + 1
  words : Words.Indexed h.names
  counted : Counted h
  tables : h.nodes = g.nodes ∧ h.rows = g.rows ∧ h.patterns = g.patterns

theorem family (ready : Available r t g owner group head) :
    ∃ h, lower.Region.family r owner group t g = .ok h ∧ Completed r t g h owner group head := by
  obtain ⟨id,u,done⟩ := stage ready
  have indexed : Words.Indexed u.names := by rw [done.names];exact ready.words
  obtain ⟨n,y,spell,ok⟩ := Words.part indexed (by rw [done.names];exact ready.names) r ready.whereAt
  let v := {u with names := y}
  let p := named r owner group head n id
  have existsAt : p.owner.val < v.bodies.val.length :=
    ready.hasOwner.trans_le done.retains.length
  have counted : Counted v := done.counted
  have room : v.members.val.length < Usize.max := by
    change u.members.val.length < Usize.max
    rw [done.members]
    exact ready.members
  obtain ⟨m,h,write,after⟩ := publish p existsAt counted room
  obtain ⟨earlier,rest⟩ := renameTable (g := u) ok.old
  have steady : Unchanged u h [] := rest.trans after.steady
  have grow := earlier.trans after.keeps
  refine ⟨h,done.continueAt n y m h spell write,?_,done.retains.trans grow,?_,
    after.length.trans done.size,?_,?_,?_,?_,after.relation,?_⟩
  · obtain ⟨k,key,property⟩ := after.property
    obtain ⟨order,pos⟩ := appended existsAt counted room write
    have same : k = m := UScalar.eq_of_val_eq (key.trans pos.symm)
    subst k
    have prior : Appends g v owner [] := done.same
    have extended : Appends g h owner [m] := prior.trans order
    obtain ⟨a,placed,arms⟩ := done.classified
    obtain ⟨b,read,same⟩ := steady id a placed (by simp)
    exact ⟨m,n,id,b,extended,property.1,after.keeps.words _ _ ok.name,read,
      same.arms_preserved arms,steady.marked done.marked (by simp)⟩
  · simpa only [List.append_nil] using done.steady.trans steady
  · rw [after.fresh]
    exact done.fresh
  · simp [after.members,v,done.members]
  · rw [after.names,←done.names]
    exact ok.size
  · rw [after.names]
    exact ok.index
  · rw [after.tables.1,after.tables.2.1,after.tables.2.2]
    exact done.tables

end RustM4.Lowering
