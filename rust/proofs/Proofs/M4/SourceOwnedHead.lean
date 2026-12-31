import Proofs.M4.FamilyHeader
import Proofs.M4.SourceOpenStart
import Proofs.M4.SourceGroupUpdate

/-! A finished clause head joins the family that an earlier clause of the
same name entered, or adds a new family without clauses. The clause then
waits while its rows are read into an empty list. Neither the new family
nor the empty list leads to a body or a row, so the jobs of the parser are
exactly the ones before. Recovery only moves the reader to the closing
parenthesis first. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery
open SourceFormJobs SourceDeclaredJobs parser.declarations

namespace SourceOwnedHead

variable {p q : Parser} {a b : raw.Tree} {ts us : Registry.Directory} {xs : List Action}

/-- The scan turns a repeated collector or a misplaced meta name into an
ordinary one. Both repairs write only pattern records. -/
private theorem signature {text root pos out}
    (call : signatures.Parser.signature p text root pos = .ok (out,q)) :
    q.tree = {p.tree with patterns := q.tree.patterns} ∧ q.stack = p.stack ∧
      q.declarations = p.declarations := by
  have stable : Targets.Repair.Stable (fun t => t = {p.tree with patterns := t.patterns}) := by
    intro s t i j x old edit
    rw [raw.Tree.rebind] at edit
    obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
    obtain ⟨⟨o,_⟩,_,edit⟩ := returned edit
    cases o
    · simp at edit
    obtain ⟨⟨_,_⟩,_,edit⟩ := returned edit
    obtain ⟨⟨o,_⟩,_,edit⟩ := returned edit
    cases o
    · simp at edit
    cases Result.ok_injective edit
    rw [old]
  obtain ⟨tree,stack⟩ := Targets.Repair.signature stable rfl call
  refine ⟨tree,stack,?_⟩
  rw [signatures.Parser.signature] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · split at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_,_,_,_,_⟩,_,call⟩ := returned call
      cases Result.ok_injective call
      rfl
    cases Result.ok_injective call
    rfl
  cases Result.ok_injective call
  rfl

/-- What finding a family changes in the groups and in the tables that list
them. A name that an earlier clause entered changes neither. Any other name
appends one group without clauses and lists it last in one table. -/
private def Entered (gs hs : List raw.Clauses) (ts us : Registry.Directory) : Prop :=
  (hs = gs ∧ Registry.Transfer ts us) ∨
    ∃ i x, hs = gs ++ [x] ∧ x.branches.val = [] ∧ Registry.Insert ts us i gs.length

private theorem find_family {start g} (call : groups.Parser.find_family p start = .ok (g,q)) :
    q.tree = {p.tree with groups := q.tree.groups} ∧ q.stack = p.stack ∧
      Entered p.tree.groups.val q.tree.groups.val p.declarations.tables.val
        q.declarations.tables.val := by
  rw [groups.Parser.find_family] at call
  obtain ⟨⟨sym,back⟩,atSlot,call⟩ := returned call
  simp only [Aeneas.Std.uncurry] at call
  cases eq : sym.group <;> rw [eq] at call
  · obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,lookup,call⟩ := returned call
    obtain ⟨_,add,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,.inr ⟨_,_,Host.pushedAny push,rfl,
      Registry.record (g := alloc.vec.Vec.len p.tree.groups) atSlot (by rfl) lookup add⟩⟩
  cases Result.ok_injective call
  exact ⟨rfl,rfl,.inl ⟨rfl,Registry.mark (y := sym) atSlot rfl⟩⟩

/-- An address that named no group before and names an empty one now leads
to no body either way. -/
private theorem Entered.arms (new : Entered a.groups.val b.groups.val ts us)
    (d : raw.Declaration) : destinations b d = destinations a d := by
  cases d with
  | Clauses j =>
    rcases new with ⟨same,_⟩ | ⟨_,x,more,empty,_⟩
    · simp only [destinations,same]
    simp only [destinations,more]
    by_cases low : j.val < a.groups.val.length
    · rw [List.getElem?_append_left low]
    rw [List.getElem?_eq_none_iff.mpr (by omega : a.groups.val.length ≤ j.val),
      List.getElem?_append_right (by omega)]
    cases j.val - a.groups.val.length <;> simp [empty]
  | _ => rfl

/-- The scopes below the head read their tables in the same order as
before. A new family at the end of one of them has no clause to add. -/
private theorem Entered.listed (new : Entered a.groups.val b.groups.val ts us)
    (ys : List Action) : waiting b (families us ys) = waiting a (families ts ys) := by
  let bodies (k : Nat) : List Job :=
    ((b.groups.val[k]?.map (·.branches.val)).getD []).map fun c => .body c.body
  have flat (ds : Registry.Directory) : waiting b (families ds ys) =
      (Registry.levels ys).flatMap fun k => (Registry.order ds k).flatMap bodies := by
    rw [←List.flatMap_assoc]
    change _ = (Registry.active ds ys).flatMap bodies
    rw [←family_handles,List.flatMap_map,waiting,declared,List.flatMap_map,List.map_flatMap]
    simp only [destinations,List.map_map]
    rfl
  have same : (fun k => (Registry.order us k).flatMap bodies) =
      fun k => (Registry.order ts k).flatMap bodies := by
    funext k
    rcases new with ⟨_,move⟩ | ⟨i,x,more,empty,add⟩
    · rw [move.same]
    by_cases here : i = k
    · subst k
      simp [add.add,bodies,more,empty]
    rw [add.same k here]
  rw [flat,same,←flat,waiting,waiting,declared,declared,funext new.arms]

/-- Every root and every path to a body survives the new bundle, the new
group and the repaired patterns, taken in this order. -/
private theorem keeps {js : List Job} (ok : Configured.Absent.Indices a)
    (shape : b = {a with patterns := b.patterns,groups := b.groups,bundles := b.bundles})
    (lists : a.bundles.val <+: b.bundles.val)
    (arms : ∀ d, destinations b d = destinations a d) (prior : Frontier a js) :
    Frontier b js ∧ (Covers a js → Covers b js) := by
  let m : raw.Tree := {a with bundles := b.bundles}
  obtain ⟨rs,source,bal,once⟩ := prior
  have first : Frontier m js := ⟨rs,fun r h => Original.extensions (t := m) ok rfl lists
    (List.prefix_refl _) (List.prefix_refl _) r (source r h),bal,once⟩
  obtain ⟨_,count,paths⟩ := update_groups (a := m) (b := {m with groups := b.groups}) (xs := js)
    rfl (fun _ _ d _ => by
      cases d with
      | Clauses i => exact arms (.Clauses i)
      | _ => rfl)
  obtain ⟨last,rest⟩ := quiet (a := {m with groups := b.groups}) (b := b) shape (count first)
  exact ⟨last,fun h => rest (paths (h.extend (b := m) ok rfl lists (List.prefix_refl _)))⟩

/-- The whole step, with or without recovery: what it writes to the tree and
the tables, and the two tasks it puts above the older ones. Entering the
shape of the head in its family changes none of these. -/
private theorem finish_head {text start} (call : groups.Parser.finish_head p text start = .ok q)
    (prior : Machine.Pending p.stack xs) :
    ∃ c : groups.Pending,
      q.tree = {p.tree with
        patterns := q.tree.patterns,groups := q.tree.groups,bundles := q.tree.bundles} ∧
      q.tree.bundles.val = p.tree.bundles.val ++ [alloc.vec.Vec.new raw.Node] ∧
      c.rows.val = p.tree.bundles.val.length ∧
      Entered p.tree.groups.val q.tree.groups.val p.declarations.tables.val
        q.declarations.tables.val ∧
      Machine.Pending q.stack (.Expr (.List c.rows .One) :: .Body (.Clause c) :: xs) := by
  rw [groups.Parser.finish_head] at call
  dsimp only at call
  split at call
  case' isTrue =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,call⟩ := returned call
  all_goals
    obtain ⟨r,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,u⟩,scan,call⟩ := returned call
    obtain ⟨⟨_,v⟩,marker,call⟩ := returned call
    obtain ⟨shape,stack,tables⟩ := signature (p := {p with input := r}) scan
    obtain ⟨same,frames,decls⟩ := Registry.Pass.output_marker marker
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨r',_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,w⟩,find,call⟩ := returned call
    obtain ⟨family,after,new⟩ := find_family (p := {v with input := r'}) find
    obtain ⟨⟨y,_⟩,fresh,call⟩ := returned call
    have last : y.tree = w.tree ∧ y.stack = w.stack ∧
        y.declarations.tables = w.declarations.tables := by
      split at fresh
      · cases Result.ok_injective fresh
        exact ⟨rfl,rfl,rfl⟩
      obtain ⟨⟨_,_⟩,edit,fresh⟩ := returned fresh
      obtain ⟨⟨⟨_,_⟩,_⟩,_,fresh⟩ := returned fresh
      cases Result.ok_injective fresh
      exact ⟨rfl,rfl,Registry.family_mut edit _⟩
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    rw [raw.Tree.bundle] at make
    obtain ⟨more,push,make⟩ := returned make
    cases Result.ok_injective make
    obtain ⟨_,plan,call⟩ := returned call
    rw [Parser.body] at plan
    obtain ⟨_,task,plan⟩ := returned plan
    cases Result.ok_injective plan
    rw [Parser.expression] at call
    obtain ⟨_,top,call⟩ := returned call
    cases Result.ok_injective call
    have stays : y.stack = p.stack := last.2.1.trans (after.trans (frames.trans stack))
    have tree : y.tree = {p.tree with patterns := y.tree.patterns,groups := y.tree.groups} := by
      rw [last.1,family]
      change ({v.tree with groups := w.tree.groups} : raw.Tree) = _
      rw [same,shape]
    have entered : Entered p.tree.groups.val y.tree.groups.val p.declarations.tables.val
        y.declarations.tables.val := by
      have groups : v.tree.groups = p.tree.groups := by rw [same,shape]
      have tabled : v.declarations = p.declarations := decls.trans tables
      rw [last.1,last.2.2,←groups,←tabled]
      exact new
    have before : y.tree.bundles = p.tree.bundles := by rw [tree]
    exact ⟨_,congrArg (fun t : raw.Tree => {t with bundles := more}) tree,
      (Host.pushedAny push).trans (by rw [before]),congrArg (·.val.length) before,entered,
      Targets.pushed (Targets.pushed (by rw [stays]; exact prior) task) top⟩

end SourceOwnedHead

open SourceOwnedHead

/-- Finishing a clause head keeps every root of the tasks below it. -/
theorem source_head_action (start : groups.HeadStart) : Preserves (.Body (.Head start)) := by
  intro w p s xs q seen _ pop pending root step _
  obtain ⟨c,shape,lists,place,new,stack⟩ := finish_head (p := {p with stack := s}) step pending
  have before : p.tree.bundles.val <+: q.tree.bundles.val := ⟨_,lists.symm⟩
  have kept : saved q.tree xs = saved p.tree xs :=
    saved_before seen pop pending before (by rw [shape])
  have empty : rows q.tree c.rows = [] := by simp [SourceFormJobs.rows,lists,place]
  have same : jobs q (.Expr (.List c.rows .One) :: .Body (.Clause c) :: xs) =
      jobs p (.Body (.Head start) :: xs) := by
    have left : jobs q (.Expr (.List c.rows .One) :: .Body (.Clause c) :: xs) = parked q xs := by
      simp [jobs,needs,Blocks.consumes,parked,saved,held,empty,families,Registry.levels,
        Registry.key]
    have right : jobs p (.Body (.Head start) :: xs) = parked p xs := by
      simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,Registry.key]
    rw [left,right,parked,parked,kept,new.listed xs]
  obtain ⟨count,paths⟩ := keeps (reached_indices (p := p) seen) shape before new.arms root.1
  refine ⟨_,stack,?_⟩
  unfold Roots
  rw [same]
  refine ⟨count,fun clean => ?_⟩
  obtain ⟨cover,_,route⟩ := root.2 ((Journal.dispatch step).clean clean)
  exact ⟨paths cover,(fun h => by cases h),(fun h => by cases h),route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
