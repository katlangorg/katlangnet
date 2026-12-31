import Proofs.M4.SourceFamilyPublication
import Proofs.M4.SourceOwnedOpen
import Proofs.M4.SourceOpenStart
import Proofs.M4.SourcePropertyRoots

/-! A scope reads one row at a time. At its end it hands its waiting
families to its body, which a frame below it or the document still owns.
Every other row puts the scope back on the stack and may start a list, a
declaration or a clause head above it. The new tasks hold no job yet, and
a new name keeps the order of the families, so the jobs of the parser are
exactly the ones before. Reports and recovery only change the reader. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery
open SourceFormJobs Access.Root parser.declarations

namespace SourceOwnedScope

variable {p q : Parser} {a b : raw.Tree} {ts : Registry.Directory} {xs ys : List Action}
  {i : raw.Bundle}

/-- A task without jobs. It is no scope, and it neither takes nor gives an
expression. -/
private def Idle (a : raw.Tree) (x : Action) : Prop :=
  held a x = [] ∧ Registry.key x = [] ∧ Blocks.consumes x = false ∧ Blocks.produces x = false

/-- A step that writes only patterns and new lists, keeps the order of all
families and puts idle tasks above `ys`. -/
private structure Adds (a : raw.Tree) (ts : Registry.Directory) (ys : List Action)
    (q : Parser) : Prop where
  shape : ∃ ps ls, q.tree = {a with patterns := ps,bundles := ls}
  lists : a.bundles.val <+: q.tree.bundles.val
  tables : Registry.Transfer ts q.declarations.tables.val
  stack : ∃ new, Machine.Pending q.stack (new ++ ys) ∧ ∀ x ∈ new, Idle q.tree x

/-! ## Rows with a list of their own -/

private theorem listed (make : raw.Tree.bundle a = .ok (i,b)) :
    (∃ ls, b = {a with bundles := ls}) ∧ a.bundles.val <+: b.bundles.val ∧ rows b i = [] := by
  rw [raw.Tree.bundle] at make
  obtain ⟨_,push,make⟩ := returned make
  cases Result.ok_injective make
  exact ⟨⟨_,rfl⟩,⟨_,(Host.pushedAny push).symm⟩,
    by simp [SourceFormJobs.rows,Host.pushedAny push]⟩

/-- The list is empty when the task that will take it is pushed. -/
private theorem collects {m z : Parser} {x : BodyStep} {ps}
    (plan : Parser.body m x = .ok z) (run : Parser.expression z (.List i .One) = .ok q)
    (make : raw.Tree.bundle {a with patterns := ps} = .ok (i,m.tree))
    (up : Registry.Transfer ts m.declarations.tables.val) (prior : Machine.Pending m.stack ys)
    (idle : ∀ b, rows b i = [] → Idle b (.Body x)) : Adds a ts ys q := by
  rw [Parser.body] at plan
  obtain ⟨_,below,plan⟩ := returned plan
  cases Result.ok_injective plan
  rw [Parser.expression] at run
  obtain ⟨_,top,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨⟨ls,shape⟩,lists,empty⟩ := listed make
  refine ⟨⟨ps,ls,shape⟩,lists,up,[_,_],Targets.pushed (Targets.pushed prior below) top,?_⟩
  intro y mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨rfl,rfl,rfl,rfl⟩
  cases List.mem_singleton.mp mem
  exact idle _ empty

/-! ## Assignments -/

private theorem appended {id x} (push : raw.Tree.push_pattern a id x = .ok b) :
    ∃ ps, b = {a with patterns := ps} := by
  rw [raw.Tree.push_pattern] at push
  obtain ⟨⟨_,_⟩,_,push⟩ := returned push
  obtain ⟨⟨o,_⟩,_,push⟩ := returned push
  cases o
  · simp at push
  obtain ⟨_,_,push⟩ := returned push
  exact ⟨_,(Result.ok_injective push).symm⟩

/-- Reading a target, repaired or not, only moves the reader. -/
private theorem target {text c}
    (run : assignments.Parser.assignment_target p text = .ok (c,q)) :
    ∃ r, q = {p with input := r} := by
  rw [assignments.Parser.assignment_target] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨star,_,run⟩ := returned run
  cases star
  · cases Result.ok_injective run
    exact ⟨_,rfl⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨_,rfl⟩

private theorem targets (text id) : ∀ r t v d s o, Returns
    (fun out => (∃ ps, out.2.1 = {t with patterns := ps}) ∧ out.2.2.2.1 = d ∧
      out.2.2.2.2.1 = s)
    (assignments.Parser.assignment_loop r t v d s o text id) := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Returns
      (fun out => (∃ ps, out.2.1 = {t with patterns := ps}) ∧ out.2.2.2.1 = d ∧
        out.2.2.2.2.1 = s) (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run
    exact ⟨⟨_,rfl⟩,rfl,rfl⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨_,rfl⟩ := target read
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,rfl⟩ := appended push
  exact (ih _ _ _ _ _ _ out run :)

private theorem assignment {text} {v : ScopeState}
    (run : assignments.Parser.assignment p text v = .ok q)
    (prior : Machine.Pending p.stack ys) :
    Adds p.tree p.declarations.tables.val ys q := by
  rw [assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,fresh,run⟩ := returned run
  rw [raw.Tree.parameters] at fresh
  obtain ⟨_,_,fresh⟩ := returned fresh
  cases Result.ok_injective fresh
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨_,rfl⟩ := target read
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,rfl⟩ := appended push
  obtain ⟨⟨_,_,_,_,_,_⟩,loop,run⟩ := returned run
  obtain ⟨⟨_,rfl⟩,rfl,rfl⟩ := targets _ _ _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  exact collects plan run make (.refl _) prior fun _ h => ⟨h,rfl,rfl,rfl⟩

/-! ## Named declarations -/

/-- The task of the head waits below the first pattern. -/
private theorem begin_head {k j : Usize} {start close pub}
    (run : groups.Parser.begin_head p k j start close pub = .ok q)
    (up : Registry.Transfer ts p.declarations.tables.val) (prior : Machine.Pending p.stack ys) :
    Adds p.tree ts ys q := by
  rw [groups.Parser.begin_head] at run
  obtain ⟨⟨_,_⟩,fresh,run⟩ := returned run
  rw [raw.Tree.parameters] at fresh
  obtain ⟨_,_,fresh⟩ := returned fresh
  cases Result.ok_injective fresh
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  rw [Parser.body] at plan
  obtain ⟨_,push,plan⟩ := returned plan
  cases Result.ok_injective plan
  have head := Targets.pushed prior push
  obtain ⟨closed,_,run⟩ := returned run
  cases closed
  case true =>
    cases Result.ok_injective run
    refine ⟨⟨_,_,rfl⟩,List.prefix_refl _,up,[_],head,?_⟩
    simp [Idle,held,Registry.key,Blocks.consumes,Blocks.produces]
  rw [patterns.Parser.pattern_item] at run
  obtain ⟨_,more,run⟩ := returned run
  rw [patterns.Parser.schedule_pattern] at more run
  obtain ⟨_,next,more⟩ := returned more
  cases Result.ok_injective more
  obtain ⟨_,first,run⟩ := returned run
  cases Result.ok_injective run
  refine ⟨⟨_,_,rfl⟩,List.prefix_refl _,up,[_,_,_],
    Targets.pushed (Targets.pushed head next) first,?_⟩
  simp [Idle,held,Registry.key,Blocks.consumes,Blocks.produces]

/-- Entering a name and marking it as a property keep the order of the families. -/
private theorem named {text pub close} {v : ScopeState}
    (run : declarations.Parser.named p text v pub close = .ok q)
    (prior : Machine.Pending p.stack ys) :
    Adds p.tree p.declarations.tables.val ys q := by
  rw [declarations.Parser.named.eq_def] at run
  obtain ⟨u,move,run⟩ := returned run
  obtain ⟨_,rfl⟩ : ∃ r, u = {p with input := r} := by
    cases pub
    · cases Result.ok_injective move
      exact ⟨_,rfl⟩
    obtain ⟨⟨_,_⟩,_,move⟩ := returned move
    cases Result.ok_injective move
    exact ⟨_,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,intern,run⟩ := returned run
  obtain ⟨⟨x,_⟩,lookup,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨bit,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  have up := (Registry.symbol intern).trans
    (Registry.mark (y := {x with property := bit}) lookup rfl)
  cases close
  case some =>
    dsimp only at run
    exact (begin_head run up prior :)
  obtain ⟨⟨_,_⟩,marker,run⟩ := returned run
  obtain ⟨tree,stack,tables⟩ := Registry.Pass.output_marker marker
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  rw [tree] at make
  exact collects plan run make (by rw [tables]; exact up) (by rw [stack]; exact prior)
    fun _ h => ⟨h,rfl,rfl,rfl⟩

/-! ## The other rows -/

private theorem reserved_literal {stop}
    (run : declarations.Parser.reserved_literal p stop = .ok q) :
    ∃ r, q = {p with input := r} := by
  rw [declarations.Parser.reserved_literal] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨_,rfl⟩

private theorem begin_open {u : ScopeState} (run : opens.Parser.begin_open p u = .ok q)
    (prior : Machine.Pending p.stack xs) :
    Adds p.tree p.declarations.tables.val (.Body (.Scope {u with «open» := true}) :: xs) q := by
  obtain ⟨tables,_,_,push,rest⟩ := (source_open_frame (p := p) (q := q)).1 u run
  have again := Targets.pushed prior push
  have up : Registry.Transfer p.declarations.tables.val q.declarations.tables.val := by
    rw [tables]
    exact .refl _
  rcases rest with ⟨tree,stack⟩ | ⟨_,_,make,above⟩
  · exact ⟨⟨_,_,tree⟩,by rw [tree],up,[],stack ▸ again,nofun⟩
  obtain ⟨⟨_,shape⟩,lists,empty⟩ := listed make
  refine ⟨⟨_,_,shape⟩,lists,up,[_],Targets.pushed again above,?_⟩
  simpa [Idle,held,Registry.key,Blocks.consumes,Blocks.produces] using empty

/-- The end of the scope runs `complete_groups`. Every other row puts the
scope back and adds idle tasks above it. -/
private theorem row {text} {v : ScopeState} (prior : Machine.Pending p.stack xs)
    (run : declarations.Parser.row p text v = .ok q) :
    groups.Parser.complete_groups p v = .ok q ∨ ∃ u : ScopeState, u.table = v.table ∧
      Adds p.tree p.declarations.tables.val (.Body (.Scope u) :: xs) q := by
  rw [declarations.Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨final,_,run⟩ := returned run
  cases final
  case true => exact .inl run
  obtain ⟨closing,_,run⟩ := returned run
  cases closing
  case true =>
    obtain ⟨⟨_,_⟩,pick,run⟩ := returned run
    rcases v with ⟨body,table,place,items,opened⟩
    cases place <;> cases Result.ok_injective pick
    case Root =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      rw [Parser.body] at run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact .inr ⟨_,rfl,⟨_,_,rfl⟩,List.prefix_refl _,.refl _,[],
        Targets.pushed prior push,nofun⟩
    all_goals exact .inl run
  right
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨graced,_,run⟩ := returned run
  obtain ⟨⟨_,t,_,d,s,_⟩,skip,run⟩ := returned run
  obtain ⟨rfl,rfl,rfl⟩ : t = p.tree ∧ d = p.declarations ∧ s = p.stack := by
    cases graced
    · cases Result.ok_injective skip
      exact ⟨rfl,rfl,rfl⟩
    obtain ⟨⟨_,_⟩,_,skip⟩ := returned skip
    obtain ⟨⟨_,_⟩,post,skip⟩ := returned skip
    rw [patterns.Parser.consume_postfix] at post
    obtain ⟨_,_,post⟩ := returned post
    cases Result.ok_injective post
    obtain ⟨_,_,skip⟩ := returned skip
    obtain ⟨_,_,skip⟩ := returned skip
    cases Result.ok_injective skip
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,pick,run⟩ := returned run
  cases opening
  case true =>
    exact ⟨{v with items := true,«open» := true},rfl,(begin_open run prior :)⟩
  refine ⟨{v with items := true},rfl,?_⟩
  obtain ⟨_,plan,run⟩ := returned run
  rw [Parser.body] at plan
  obtain ⟨_,push,plan⟩ := returned plan
  cases Result.ok_injective plan
  have again := Targets.pushed prior push
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    rw [Parser.expression] at run
    obtain ⟨_,top,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨⟨_,_,rfl⟩,List.prefix_refl _,.refl _,[_],Targets.pushed again top,?_⟩
    simp [Idle,held,Registry.key,Blocks.consumes,Blocks.produces]
  | Open => cases Result.ok_injective pick
  | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨⟨_,_,rfl⟩,List.prefix_refl _,.refl _,[],again,nofun⟩
  | Reserved =>
    obtain ⟨_,rfl⟩ := reserved_literal run
    exact ⟨⟨_,_,rfl⟩,List.prefix_refl _,.refl _,[],again,nofun⟩
  | Binding => exact (assignment run again :)
  | Property | PublicProperty | Clause | PublicClause => exact (named run again :)

/-! ## The jobs -/

/-- Idle tasks add no job, no scope and no use of the last result. -/
private theorem above {new : List Action} (idle : ∀ x ∈ new, Idle a x)
    (off : needs ys = false) :
    needs (new ++ ys) = false ∧ saved a (new ++ ys) = saved a ys ∧
      Registry.levels (new ++ ys) = Registry.levels ys ∧ (Routed ys → Routed (new ++ ys)) := by
  induction new with
  | nil => exact ⟨off,rfl,rfl,id⟩
  | cons x new ih =>
    obtain ⟨empty,level,takes,gives⟩ := idle x List.mem_cons_self
    obtain ⟨rest,save,same,route⟩ := ih fun y mem => idle y (List.mem_cons_of_mem _ mem)
    refine ⟨?_,?_,?_,fun h => ?_⟩
    · cases x <;> first | exact takes | exact rest
    · rw [saved,List.cons_append,List.flatMap_cons,empty]
      exact save
    · rw [Registry.levels,List.cons_append,List.flatMap_cons,level]
      exact same
    cases x <;> first | exact route h | exact ⟨fun on => by simp [gives] at on,route h⟩

/-- New lists and patterns leave every root and every path to a body in place. -/
private theorem keeps {js : List Job} {ps ls} (ok : Configured.Absent.Indices a)
    (shape : b = {a with patterns := ps,bundles := ls})
    (lists : a.bundles.val <+: b.bundles.val) (prior : Frontier a js) :
    Frontier b js ∧ (Covers a js → Covers b js) := by
  subst shape
  obtain ⟨rs,source,bal,once⟩ := prior
  have first : Frontier {a with bundles := ls} js :=
    ⟨rs,fun r h => Original.extensions (t := {a with bundles := ls}) ok rfl lists
      (List.prefix_refl _) (List.prefix_refl _) r (source r h),bal,once⟩
  obtain ⟨last,rest⟩ := quiet (b := {a with patterns := ps,bundles := ls}) rfl first
  exact ⟨last,fun h =>
    rest (h.extend (b := {a with bundles := ls}) ok rfl lists (List.prefix_refl _))⟩

/-- With the scope back below idle tasks the parser has the same jobs as before the row. -/
private theorem resumed {w : Driver.SourceFile} {s} {v u : ScopeState}
    (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Body (.Scope v)),s))
    (pending : Machine.Pending s xs) (root : Roots p (.Body (.Scope v) :: xs))
    (level : u.table = v.table)
    (adds : Adds p.tree p.declarations.tables.val (.Body (.Scope u) :: xs) q)
    (clean : Journal.Clean (Journal.stamp q.input) → Journal.Clean (Journal.stamp p.input)) :
    Active q := by
  obtain ⟨⟨ps,ls,shape⟩,lists,tables,new,stack,idle⟩ := adds
  obtain ⟨off,save,levels,route⟩ := above (ys := .Body (.Scope u) :: xs) idle rfl
  have kept : saved q.tree xs = saved p.tree xs :=
    saved_before seen pop pending lists (by rw [shape])
  have same : jobs q (new ++ .Body (.Scope u) :: xs) = jobs p (.Body (.Scope v) :: xs) := by
    have old := parked_same (xs := .Body (.Scope u) :: xs) tables (by rw [shape]) kept
    rw [jobs,off,ite_eq_right (by decide),parked,save,families,levels]
    change parked q (.Body (.Scope u) :: xs) = parked p (.Body (.Scope v) :: xs)
    rw [old]
    simp [parked,saved,held,families,Registry.levels,Registry.key,level]
  obtain ⟨count,paths⟩ := keeps (reached_indices (p := p) seen) shape lists root.1
  refine ⟨_,stack,?_⟩
  unfold Roots
  rw [same]
  refine ⟨count,fun h => ?_⟩
  obtain ⟨cover,routed⟩ := root.2 (clean h)
  exact ⟨paths cover,route routed⟩

end SourceOwnedScope

open SourceOwnedScope

/-- Reading the next row of a scope keeps the parser's jobs accounted for. The row
may end the scope, be reported or start more work above the scope. -/
theorem source_scope_action (v : ScopeState) : Preserves (.Body (.Scope v)) := by
  intro w p s xs q seen live pop pending root step _
  rcases row (p := {p with stack := s}) pending step with call | ⟨u,level,adds⟩
  · exact finish_scope seen live pop pending root
      (((SourceOwnedOpen.popped seen pop pending).2.1 _ rfl).inside p) step call
  exact resumed seen pop pending root level adds (Journal.dispatch step).clean

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
