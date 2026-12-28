import Proofs.M4.Projections

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {r : lower.Region} {t : Slice U16}
  {tree : raw.Tree} {owner : graph.Instance} {left : Nat}

theorem assignment {id : raw.Patterns} {v : Vec raw.Pattern} {b : raw.Body} (i j : Usize)
    (start : Prepared g (4 + 12*v.val.length + left)) (ownerAt : owner.val < g.bodies.val.length)
    (lookup : tree.patterns.val[id.val]? = some v) (valid : ∀ a ∈ v.val, Flat t a)
    (fits : r.bodies.val + b.val < g.bodies.val.length) :
    ∃ h ms, Entered r t tree owner (.Assignment i j id b) g h ms left ∧
      ms.length = 1 + v.val.length := by
  obtain ⟨n,y,spell,known⟩ := Words.synthetic start.indexed
    (by have := start.space.words;omega) r.unit i true
  let a := {g with names := y}
  have named : Added g a owner [] [] (1+(v.val.length + 2 + (11*v.val.length + left))) :=
    (start.restrict (show 1+(1+(v.val.length + 2 + (11*v.val.length + left))) ≤ _ by omega)).word known owner
  obtain ⟨holder,here,edge⟩ := body_at r b (fits.trans_le g.bodies.property).le
  have within : holder.val < g.bodies.val.length := by unfold Edge at edge; rwa [edge]
  have read : a.bodies.val[holder.val]? = some g.bodies.val[holder.val] := List.getElem?_eq_getElem within
  let h := put a holder {g.bodies.val[holder.val] with assignment := some (.Holder j)}
  have kept : Added g h owner [] [] (1+(v.val.length + 2 + (11*v.val.length + left))) :=
    named.trans (named.after.holder owner read j)
  let p : graph.Property := ⟨owner,n,none,holder,false,none⟩
  obtain ⟨m,u,declare,added⟩ := kept.after.published p (ownerAt.trans_le kept.grows.length)
  have patterns : raw.Tree.pattern_list tree id = .ok (alloc.vec.Vec.deref v) := by
    simp [raw.Tree.pattern_list,fetch,lookup]
  have vals : ∀ x ∈ (alloc.vec.Vec.deref v).val, Flat t x := by rwa [deref_val]
  obtain ⟨sigId,w,get,formed,_⟩ := unpack (left := 11*v.val.length+left) r owner
    (g := u) (by rw [deref_val];exact added.after) vals
  have before : Added g w owner [m] [] (11*v.val.length+left) :=
    (kept.trans added).trans formed
  have tail : Rest (enumerated v).iter v.val := iterates _
  obtain ⟨z,ms,run,final,size,all⟩ := targets_all tail (by simp [enumerated]) valid p sigId
    before.after (ownerAt.trans_le before.grows.length) r
  refine ⟨z,m::ms,⟨before.trans final,?_,?_⟩,by simp [size,Nat.add_comm]⟩
  · have member := declared_member kept.after (ownerAt.trans_le kept.grows.length) declare
    have origin : Words.Spells a.names n (.synthetic r.unit i true) := known.«name»
    have hold : CoreView.Unpacked r t tree z owner i id b (m::ms) :=
      ⟨v,m,ms,n,holder,sigId,lookup,rfl,(formed.trans final).grows.members _ _ member,
        (added.trans (formed.trans final)).grows.words _ _ origin,edge,all⟩
    simpa only [List.append_nil] using (CoreView.Declarations.assignment (j := j) hold .nil)
  · intro it next advanceAt
    rw [lower.Region.members_loop,advanceAt,bind_ok]
    simp [spell,here]
    rw [edit read,bind_ok]
    simp
    rw [declare,bind_ok,patterns]
    simp
    simp only [lower.Region.assignment,get,bind_ok,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    unfold enumerated at run
    simp
    rw [run,bind_ok]

theorem enter {p : raw.Declaration} {bound : Nat}
    (valid : ValidMember r t tree bound p) (inside : bound ≤ g.bodies.val.length)
    (start : Prepared g (cost tree p + left)) (ownerAt : owner.val < g.bodies.val.length)
    (fresh : Fresh g (writes r tree p)) :
    ∃ h ms, Entered r t tree owner p g h ms left := by
  cases valid with
  | single word body =>
    exact singleProperty start ownerAt word (body.trans_le inside)
  | family lookup front word one fits =>
    simp only [writes,lookup] at fresh
    exact groupProperty start ownerAt lookup front word one
      (fun c m => ⟨(fits c m).1.trans_le inside,(fits c m).2⟩) fresh
  | @assignment i j _ _ _ lookup flat fits =>
    simp only [cost,lookup] at start
    obtain ⟨h,ms,done,_⟩ := assignment i j start ownerAt lookup flat (fits.trans_le inside)
    exact ⟨h,ms,done⟩

end RustM4.Lowering
