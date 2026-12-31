import Proofs.M4.SourceOpenFrame
import Proofs.M4.SourceCloseAction
import Proofs.M4.SourceParserTail

/-! The scope returns to the stack even when no target follows the
keyword. Its table stays live and any new target list starts empty.
Extending the tables cannot change where the old rows lead. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery
open SourceFormJobs parser.declarations

variable {a b : raw.Tree} {js : List Job}

private theorem child {k : raw.Node} {ys : List Job}
    (record : Original b ⟨.row k,ys,0⟩) :
    ∃ e, b.nodes.val[k.val]? = some e ∧ ys ⊆ uses b e.form := by
  cases record with
  | row get => exact ⟨_,get,List.Subset.refl _⟩

theorem Covers.extend (old : Covers a js) (ok : Configured.Absent.Indices a)
    (shape : b = {a with bundles := b.bundles,nodes := b.nodes})
    (lists : a.bundles.val <+: b.bundles.val)
    (nodes : a.nodes.val <+: b.nodes.val) : Covers b js := by
  have bodies : b.bodies = a.bodies := by rw [shape]
  intro i s get nonempty
  obtain ⟨j,mem,path⟩ := old i s (by rwa [←bodies]) nonempty
  refine ⟨j,mem,path.transport (fun _ _ read => ?_) (fun _ u read => ?_)⟩
  · exact child (Original.extensions ok (by rw [shape]) lists nodes (by rw [bodies])
      _ (.row read))
  obtain ⟨left,right⟩ := ok.rows _ (List.mem_of_getElem? read)
  refine ⟨u,by rwa [bodies],?_,fun d h => ⟨h,?_⟩⟩
  · rw [source_rows,source_rows,stored_rows lists left,stored_rows lists right]
  rw [shape]
  cases d <;> rfl

variable {w : Driver.SourceFile} {p q : Parser} {s : katlang_kernel.parser.Stack}
    {xs : List Action} {state : ScopeState}

theorem open_begin (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Body (.Scope state)),s))
    (pending : Machine.Pending s xs) (root : Roots p (.Body (.Scope state) :: xs))
    (call : opens.Parser.begin_open {p with stack := s} state = .ok q)
    (clean : Journal.Clean (Journal.stamp q.input) → Journal.Clean (Journal.stamp p.input)) :
    Active q := by
  obtain ⟨tables,_,_,push,work⟩ :=
    (source_open_frame (p := {p with stack := s}) (q := q)).1 state call
  change q.declarations = p.declarations at tables
  have again := Targets.pushed pending push
  let next := Action.Body (.Scope {state with «open» := true})
  rcases work with ⟨tree,stack⟩ | ⟨out,start,make,target⟩
  · change q.tree = p.tree at tree
    refine ⟨next :: xs,stack.symm ▸ again,?_⟩
    have same : jobs q (next :: xs) = jobs p (.Body (.Scope state) :: xs) := by
      simp only [jobs,needs,Blocks.consumes,next,parked,tree,tables]
      rfl
    unfold Roots
    rw [same,tree]
    exact ⟨root.1,fun h => root.2 (clean h)⟩
  have more := Targets.pushed again target
  change raw.Tree.bundle p.tree = .ok (out,q.tree) at make
  rw [raw.Tree.bundle] at make
  obtain ⟨v,push,make⟩ := returned make
  have pair := Result.ok_injective make
  have place : out = alloc.vec.Vec.len p.tree.bundles := congrArg Prod.fst pair.symm
  have shape : q.tree = {p.tree with bundles := v} := congrArg Prod.snd pair.symm
  have lists : p.tree.bundles.val <+: q.tree.bundles.val :=
    ⟨_,by rw [shape]; exact (Host.pushedAny push).symm⟩
  have empty : rows q.tree out = [] := by
    simp [SourceFormJobs.rows,shape,place,Host.pushedAny push]
  let frame := Action.Body (.Target ⟨{state with «open» := true},start,out⟩)
  have old : parked q (next :: xs) = parked p (.Body (.Scope state) :: xs) := by
    have savedEq := saved_before (b := q.tree) seen pop pending lists (by rw [shape])
    change saved q.tree xs ++ waiting q.tree (families q.declarations.tables.val (next :: xs)) =
      saved p.tree xs ++ waiting p.tree (families p.declarations.tables.val (.Body (.Scope state) :: xs))
    rw [savedEq,tables,shape]
    rfl
  have same : jobs q (frame :: next :: xs) = jobs p (.Body (.Scope state) :: xs) := by
    change parked q (frame :: next :: xs) = parked p (.Body (.Scope state) :: xs)
    rw [←old]
    simp [frame,parked,saved,held,empty,families,Registry.levels,Registry.key]
  refine ⟨frame :: next :: xs,more,?_⟩
  unfold Roots
  rw [same]
  have ok := reached_indices (p := p) seen
  constructor
  · obtain ⟨rs,source,bal,once⟩ := root.1
    exact ⟨rs,fun r h => Original.extensions ok (by rw [shape]) lists
      (by rw [shape]) (by rw [shape]) _ (source r h),bal,once⟩
  intro h
  obtain ⟨paths,route⟩ := root.2 (clean h)
  exact ⟨paths.extend ok (by rw [shape]) lists (by rw [shape]),(fun h => by cases h),route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
