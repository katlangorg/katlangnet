import Proofs.M4.SourceSelectingBase
import Proofs.M4.ScopeLimits
import Proofs.M4.RootSettle
import Proofs.M4.SourceScheduledResolution

/-! The child lists that the scope builder leaves form a tree. A body joins one
list when the builder enters it, and the body of that list was entered before. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceChoosing SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}

/-- How each body was entered, if it was, and its child list. -/
private abbrev Marks := List (Option scope.Ingress × alloc.vec.Vec graph.Instance)

private def marks (s : scope.Scopes) : Marks := s.levels.val.map fun l => (l.ingress,l.children)

/-- The place of a body in the order, or zero. -/
private def place (xs : List graph.Instance) (i : graph.Instance) : Nat := if i ∈ xs then xs.idxOf i + 1 else 0

private theorem place_le (xs : List graph.Instance) (i : graph.Instance) : place xs i ≤ xs.length := by
  unfold place
  split
  · rename_i mem; exact List.idxOf_lt_length_of_mem mem
  · exact Nat.zero_le _

private theorem place_old {xs : List graph.Instance} {b i : graph.Instance} (ne : i ≠ b) :
    place (xs ++ [b]) i = place xs i := by
  unfold place
  by_cases mem : i ∈ xs
  · simp [mem,List.idxOf_append_of_mem mem]
  · simp [mem,ne]

private theorem place_new {xs : List graph.Instance} {b : graph.Instance} (fresh : b ∉ xs) :
    place (xs ++ [b]) b = xs.length + 1 := by
  unfold place
  simp [List.idxOf_append_of_notMem fresh]

/-- An entered body stands in the order. Each child was entered after the body whose list has it, and
a body that has not been entered has no child. -/
private structure Planting (ms : Marks) (xs : List graph.Instance) : Prop where
  taken : ∀ i ∈ xs, ∃ a v, ms[i.val]? = some (some a,v)
  inside : ∀ m ∈ ms, ∀ x ∈ m.2.val, x ∈ xs
  later : ∀ (i : graph.Instance) o v, ms[i.val]? = some (o,v) → ∀ x ∈ v.val, place xs i < place xs x
  empty : ∀ (i : Nat) v, ms[i]? = some (none,v) → v.val = []
  once : ((ms.map fun m => m.2).map fun v => v.val).flatten.Nodup

private theorem set_same {α : Type} {xs : List α} {i : Nat} {x : α} (read : xs[i]? = some x) : xs.set i x = xs := by
  obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp read
  rw [←eq]
  exact List.set_getElem_self low

/-- The builder enters a body. -/
private theorem Planting.enter {ms : Marks} {xs : List graph.Instance} (q : Planting ms xs) {b c : graph.Instance}
    {a : scope.Ingress} {o : Option scope.Ingress} {u v w : alloc.vec.Vec graph.Instance}
    (here : ms[b.val]? = some (none,v)) (there : ms[c.val]? = some (o,u)) (alive : o ≠ none) (ne : b ≠ c)
    (grown : w.val = u.val ++ [b]) : Planting ((ms.set b.val (some a,v)).set c.val (o,w)) (xs ++ [b]) := by
  have apart : b.val ≠ c.val := fun h => ne (UScalar.eq_of_val_eq h)
  have fresh : b ∉ xs := fun mem => by
    obtain ⟨a,v',read⟩ := q.taken b mem
    rw [here] at read; cases read
  have none' := q.empty b.val v here
  have low := (List.getElem?_eq_some_iff.mp here).1
  have low' := (List.getElem?_eq_some_iff.mp there).1
  have atC : ((ms.set b.val (some a,v)).set c.val (o,w))[c.val]? = some (o,w) :=
    List.getElem?_set_self (by rw [List.length_set]; exact low')
  have atB : ((ms.set b.val (some a,v)).set c.val (o,w))[b.val]? = some (some a,v) := by
    rw [List.getElem?_set_ne (Ne.symm apart),List.getElem?_set_self low]
  have far : ∀ i : Nat, i ≠ b.val → i ≠ c.val → ((ms.set b.val (some a,v)).set c.val (o,w))[i]? = ms[i]? := by
    intro i one two
    rw [List.getElem?_set_ne (Ne.symm two),List.getElem?_set_ne (Ne.symm one)]
  have known := List.mem_of_getElem? there
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i mem
    by_cases two : i.val = c.val
    · rw [two,atC]
      cases o with
      | none => exact absurd rfl alive
      | some a => exact ⟨a,w,rfl⟩
    by_cases one : i.val = b.val
    · rw [one,atB]; exact ⟨a,v,rfl⟩
    rw [far _ one two]
    rcases List.mem_append.mp mem with old | last
    · exact q.taken i old
    · exact absurd (congrArg UScalar.val (List.mem_singleton.mp last)) one
  · intro m mem x hx
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact List.mem_append_left _ (q.inside m mem x hx)
      · rw [none'] at hx; cases hx
    · rw [grown] at hx
      rcases List.mem_append.mp hx with old | last
      · exact List.mem_append_left _ (q.inside _ known x old)
      · rw [List.mem_singleton.mp last]; simp
  · intro i o' v' read x mem
    by_cases two : i.val = c.val
    · obtain rfl : i = c := UScalar.eq_of_val_eq two
      rw [atC] at read
      cases read
      rw [grown] at mem
      rcases List.mem_append.mp mem with old | last
      · have ne' : x ≠ b := fun eq => fresh (eq ▸ q.inside _ known x old)
        rw [place_old (Ne.symm ne),place_old ne']
        exact q.later i o u there x old
      · rw [List.mem_singleton.mp last,place_old (Ne.symm ne),place_new fresh]
        exact Nat.lt_succ_of_le (place_le xs i)
    by_cases one : i.val = b.val
    · rw [one,atB] at read
      cases read
      rw [none'] at mem; cases mem
    rw [far _ one two] at read
    have ne' : x ≠ b := fun eq => fresh (eq ▸ q.inside _ (List.mem_of_getElem? read) x mem)
    have ne'' : i ≠ b := fun eq => one (congrArg UScalar.val eq)
    rw [place_old ne'',place_old ne']
    exact q.later i o' v' read x mem
  · intro i v' read
    by_cases two : i = c.val
    · rw [two,atC] at read
      cases read
      exact absurd rfl alive
    by_cases one : i = b.val
    · rw [one,atB] at read; cases read
    rw [far _ one two] at read
    exact q.empty i v' read
  · have lists : ((ms.set b.val (some a,v)).set c.val (o,w)).map (fun m => m.2) =
        (ms.map fun m => m.2).set c.val w := by
      rw [List.map_set,List.map_set]
      congr 1
      exact set_same (by rw [List.getElem?_map,here]; rfl)
    rw [lists]
    refine (spread_set _ c.val u w b (by rw [List.getElem?_map,there]; rfl) grown).nodup_iff.mpr ?_
    refine List.nodup_append.mpr ⟨q.once,by simp,?_⟩
    intro x mem y one eq
    obtain rfl := List.mem_singleton.mp one
    subst eq
    obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp mem
    obtain ⟨v',hv,rfl⟩ := List.mem_map.mp hl
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
    exact fresh (q.inside m hm x mem)

private theorem marked {i : graph.Instance} {l : scope.Level} (read : s.levels.val[i.val]? = some l) :
    (marks s)[i.val]? = some (l.ingress,l.children) := by
  unfold marks
  rw [List.getElem?_map,read]
  rfl

private theorem planting_start {base math : graph.Algorithm} (start : Initial s g p base math) :
    Planting (marks s) s.order.val := by
  obtain ⟨l,u,v,_,_,_,_,children,levels⟩ := start.levels
  have all : ∀ m ∈ marks s, m.2.val = [] := by
    intro m mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    rw [levels] at hk
    rcases List.mem_or_eq_of_mem_set hk with hk | rfl
    · rcases List.mem_or_eq_of_mem_set hk with hk | rfl
      · rw [List.eq_of_mem_replicate hk]; exact children
      · exact children
    · exact children
  rw [start.order]
  refine ⟨by simp,fun m mem x hx => ?_,fun i o v read x hx => ?_,
    fun i v read => all _ (List.mem_of_getElem? read),?_⟩
  · rw [all m mem] at hx; cases hx
  · have := all _ (List.mem_of_getElem? read)
    change v.val = [] at this
    rw [this] at hx; cases hx
  · have none' : ((marks s).map (fun m => m.2) |>.map fun v => v.val).flatten = [] := by
      rw [List.flatten_eq_nil_iff]
      intro l mem
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hv
      exact all m hm
    rw [none']
    exact List.nodup_nil

private theorem planting_walk (links : Edges g) {xs ts : Jobs} (path : Prefix g p s xs t ts)
    (work : LocatedWork g p s xs) (start : Planting (marks s) s.order.val) : Planting (marks t) t.order.val := by
  induction path with
  | refl => exact start
  | @next t u x ts us earlier event ih =>
    have located := earlier.located links work
    cases event with
    | shared | present | last | child => exact ih
    | @openLevel e a l outer _ jobs slot _ registered =>
      obtain ⟨o,read,full⟩ := (located.2 _ List.mem_cons_self).container_alive
      cases Option.some.inj (read.symm.trans slot.ancestor)
      obtain ⟨v,k,cs,_,grown,levels,_,_⟩ := registered.placed
      have lists : marks u = ((marks t).set e.body.val (some e.ingress,l.children)).set (container t e).val
          (outer.ingress,cs) := by
        unfold marks
        rw [levels,List.map_set,List.map_set]
        rfl
      rw [lists,registered.order]
      exact ih.enter (by rw [marked slot.level,slot.unset]) (marked read) full slot.separate grown
    | @occurrence n e l r _ next _ _ here _ record =>
      obtain ⟨v,_,levels⟩ := record.levels
      have same : marks u = marks t := by
        unfold marks
        rw [levels,List.map_set]
        have at' := marked here
        exact set_same at'
      rw [same,record.order]
      exact ih

private theorem planting_origins {entry : Option graph.Instance} (links : Edges g)
    (source : Completion.ScopeOrigins g p entry s) : Planting (marks s) s.order.val := by
  obtain ⟨base,math,first,last,data,start,_,_,_,history,_,_,_,_,_,order,_,flags⟩ := source
  have done : Planting (marks last) last.order.val := by
    cases entry with
    | none =>
      change last = first at history
      rw [history]
      exact planting_start start
    | some i =>
      obtain ⟨a,read,path⟩ := history
      exact planting_walk links path (start.located data links read) (planting_start start)
  have same : marks s = marks last := by
    unfold marks
    generalize s.levels.val = ys at flags
    generalize last.levels.val = xs at flags
    clear done order
    induction flags with
    | nil => rfl
    | cons eq _ ih => rw [List.map_cons,List.map_cons,ih,eq]
  rw [same,order]
  exact done

/-- Settlement keeps the child lists and the order. -/
private theorem updated {o : scope.Scopes} (u : Settlement.Updates s o) : marks s = marks o ∧ s.order = o.order := by
  induction u with
  | refl => exact ⟨rfl,rfl⟩
  | promoted _ _ ih | excluded _ _ ih => exact ih
  | @flag s o id l _ read ih =>
    refine ⟨?_,ih.2⟩
    rw [←ih.1]
    show (RustM3.write s.levels id _).val.map _ = _
    rw [RustM3.write_val,List.map_set]
    have at' := marked read
    exact set_same at'

private theorem planting_tree (q : Planting (marks s) s.order.val) : Branching s := by
  refine ⟨?_,⟨place s.order.val,fun i l read x mem => q.later i _ _ (marked read) x mem⟩,
    fun i l _ read x mem => q.inside _ (List.mem_of_getElem? (marked read)) x mem,fun i mem => ?_⟩
  · have := q.once
    unfold marks at this
    rw [List.map_map,List.map_map] at this
    exact this
  · obtain ⟨a,v,read⟩ := q.taken i mem
    have low := (List.getElem?_eq_some_iff.mp read).1
    unfold marks at low
    rwa [List.length_map] at low

/-- **The child lists of a settled program form a tree.** -/
theorem source_scope_tree {l : Loaded} {a : Analysis} {f : «structure».Facts} {k : «structure».solve.Layers}
    {m : budget.Meter} (_narrow : NarrowRoom) (_few : FallbackRoom) (state : Schedule.Settled l a s f k m)
    (_clean : m.failure = none) : Branching s := by
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup Expansion.ParserJobs.source_parser_actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := input
  have q := planting_origins edges first.owners
  obtain ⟨same,order⟩ := updated (Settlement.updates run)
  rw [←same,←order] at q
  exact planting_tree q

end RustM4.Configured.SourceSelecting
