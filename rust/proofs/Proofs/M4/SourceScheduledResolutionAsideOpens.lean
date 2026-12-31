import Proofs.M4.SourceScheduledResolutionAsideDeclarations
import Proofs.M4.SourceScheduledResolutionAsideExpressions

/-! A normalized path takes its receivers from values and its names from
the addresses that were set aside, so its result is a value again. -/

namespace RustM4.Configured.SourceScheduledResolution.Aside.Pass

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root
open Targets.Pass (View)
open declarations

variable {F : Nat → Prop}
variable {p q : Parser} {n i : raw.Node}

theorem open_error (p : Parser) (reason n) :
    Stays F p.tree p.stack p.result (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' frame_step

theorem marked {reason} (run : opens.Parser.open_error p reason n = .ok q) :
    q.tree = p.tree ∧ q.stack = p.stack ∧ q.result = p.result := by
  rw [opens.Parser.open_error] at run
  obtain ⟨t,_,run⟩ := returned run
  cases k : t.span <;> rw [k] at run <;> obtain ⟨_,_,run⟩ := returned run <;>
    cases Result.ok_injective run <;> exact ⟨rfl,rfl,rfl⟩

private theorem to_root : ∀ (p : Parser) path n,
    Returns (fun out => Valid F p → Inside F p.tree n →
      State F out.2.1 out.2.2.2.2.1 out.2.2.2.2.2.1 ∧ Inside F out.2.1 out.2.2.2.2.2.2.2)
      (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n,
      Returns (fun out => Valid F p → Inside F p.tree n →
        State F out.2.1 out.2.2.2.2.1 out.2.2.2.2.2.1 ∧ Inside F out.2.1 out.2.2.2.2.2.2.2)
        (loop p path n))
  · frame_admissible
  intro loop ih p path n out run ok here
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot =>
    obtain ⟨u,note,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have same : u.tree = p.tree ∧ u.stack = p.stack ∧ u.result = p.result := by
      split at note
      · exact marked note
      cases Result.ok_injective note
      exact ⟨rfl,rfl,rfl⟩
    refine ih u _ _ out run ?_ ?_
    · rwa [Valid,same.1,same.2.1,same.2.2]
    rw [same.1]
    exact (ok.tree.dot (read get) form).1
  all_goals cases Result.ok_injective run; exact ⟨ok,here⟩

/-- Taking the Grace off keeps a value a value and a spare name spare. -/
theorem ungrace (run : opens.Parser.ungrace p n = .ok (i,q)) (ok : Valid F p) :
    q.tree = p.tree ∧ Valid F q ∧ (Inside F p.tree n → Inside F p.tree i) ∧
      (F n.val → F i.val) := by
  rw [opens.Parser.ungrace] at run
  obtain ⟨e,get,run⟩ := returned run
  have hit := read get
  cases h : e.form <;> rw [h] at run
  case Grace =>
    obtain ⟨_,notice,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨tree,stack,result⟩ := marked notice
    refine ⟨tree,by rwa [Valid,tree,stack,result],fun here => ?_,fun aside => ?_⟩
    · have := ok.tree.nodes _ e hit here.2
      rwa [h] at this
    obtain ⟨_,same,shape⟩ := ok.tree.apart _ aside
    cases Option.some.inj (hit.symm.trans same)
    rcases shape with ⟨_,other⟩ | ⟨_,_,_,_,other,held,_⟩ <;> cases h.symm.trans other
    exact held
  all_goals cases Result.ok_injective run; exact ⟨rfl,ok,id,id⟩

private def Built (F : Nat → Prop) (out : raw.Node × Parser) := Valid F out.2 ∧ Inside F out.2.tree out.1

private theorem from_root (path) : ∀ (p : Parser) n i,
    Returns (fun out => Valid F p → Inside F p.tree n → Built F out)
      (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i,
      Returns (fun out => Valid F p → Inside F p.tree n → Built F out) (loop p n i))
  · frame_admissible
  intro loop ih p n i out run ok current
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact ⟨ok,current⟩
  obtain ⟨j,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · simp at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot =>
    obtain ⟨⟨k,v⟩,strip,run⟩ := returned run
    obtain ⟨⟨target,t⟩,emit,run⟩ := returned run
    obtain ⟨tree,after,_,still⟩ := ungrace strip ok
    have fallback := still (ok.tree.dot (read get) form).2
    rw [tree] at emit
    obtain ⟨step,node⟩ := emitted (F := F) emit (fun _ => ⟨current,fallback⟩)
    rw [← tree] at step
    exact ih {v with tree := t} target j out run (after.move step) (node ok.tree)
  all_goals simp at run

theorem normalize_open (run : opens.Parser.normalize_open p n = .ok (i,q))
    (ok : Valid F p) (here : Inside F p.tree n) : Valid F q ∧ Inside F q.tree i := by
  rw [opens.Parser.normalize_open] at run
  obtain ⟨⟨r,t,v,d,s,o,path,root⟩,down,run⟩ := returned run
  obtain ⟨⟨mid,u⟩,strip,rest⟩ := returned run
  obtain ⟨prior,start⟩ := to_root p _ _ _ down ok here
  obtain ⟨tree,after,inside,_⟩ := ungrace strip prior
  have there := inside start
  rw [← tree] at there
  exact from_root path u mid _ (i,q) rest after there

private theorem last_receiver (p : Parser) : ∀ i,
    Stays F p.tree p.stack p.result (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays F p.tree p.stack p.result (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' first | apply ih | frame_step

theorem check_target (p : Parser) (text n) :
    Stays F p.tree p.stack p.result (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' first | apply last_receiver | apply open_error | frame_step

theorem open_target (p : Parser) (xs) :
    Stays F p.tree p.stack p.result (opens.Parser.open_target p xs) := by
  intro q run start
  rw [opens.Parser.open_target] at run
  obtain ⟨mid,first,run⟩ := returned run
  have move : Valid F mid := body start mid first
  obtain ⟨quoted,_,run⟩ := returned run
  cases quoted
  · exact expr move (by trivial) run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,literal,run⟩ := returned run
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  obtain ⟨⟨_,_⟩,add,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,node,run⟩ := returned run
  obtain ⟨link,slot⟩ := emitted (F := F) url (fun _ => text literal)
  have fresh := bundle (F := F) add
  have write := put (F := F) push (fun _ => (slot move.tree).later fresh.grows)
  obtain ⟨callee,_⟩ := emitted (F := F) node (fun _ => trivial)
  refine yield_node ?_ ?_ q run
  · exact move.move (((link.trans fresh).trans write).trans callee)
  exact trivial

theorem begin_open (p : Parser) (scope : ScopeState) :
    Stays F p.tree p.stack p.result (opens.Parser.begin_open p scope) := by
  unfold opens.Parser.begin_open
  repeat' frame_step

def Copies (F : Nat → Prop) (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → parser.Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result RustM4.ParserRoom.Safe.Components) :=
  ∀ b dest i r t v c s o, Stays F t s o (f i r t v c s o b dest)

theorem copied_targets :
    Copies F opens.Parser.more_targets_loop0 ∧
    Copies F opens.Parser.more_targets_loop2 ∧
    Copies F opens.Parser.more_targets_loop4 ∧
    Copies F opens.Parser.more_targets_loop6 ∧
    Copies F opens.Parser.more_targets_loop9 ∧
    Copies F opens.Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro b dest
    first
    | apply opens.Parser.more_targets_loop0.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Stays F t s o (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Stays F t s o (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Stays F t s o (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Stays F t s o (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Stays F t s o (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Stays F t s o (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run
    dsimp only at run
    obtain ⟨entry,get,run⟩ := returned run
    cases entry
    · cases Result.ok_injective run;exact Moves.refl _ _ _
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    intro start
    obtain ⟨mid,inside⟩ := normalize_open normalize start (item start.tree get)
    exact ih j u.input a u.numbers u.declarations u.stack u.result out run
      (mid.move (put push (fun _ => inside)))

def Checks (F : Nat → Prop) (f : Usize → Parser → Slice U16 → raw.Bundle → Result RustM4.ParserRoom.Safe.Components) :=
  ∀ text dest j (p : Parser), Stays F p.tree p.stack p.result (f j p text dest)

theorem checked_targets :
    Checks F opens.Parser.more_targets_loop1 ∧
    Checks F opens.Parser.more_targets_loop3 ∧
    Checks F opens.Parser.more_targets_loop5 ∧
    Checks F opens.Parser.more_targets_loop7 ∧
    Checks F opens.Parser.more_targets_loop10 ∧
    Checks F opens.Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro text dest
    first
    | apply opens.Parser.more_targets_loop1.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays F p.tree p.stack p.result (loop j p))
    | apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays F p.tree p.stack p.result (loop j p))
    | apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays F p.tree p.stack p.result (loop j p))
    | apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays F p.tree p.stack p.result (loop j p))
    | apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays F p.tree p.stack p.result (loop j p))
    | apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Stays F p.tree p.stack p.result (loop j p))
    · frame_admissible
    intro loop ih j p out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Moves.refl _ _ _
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    exact Moves.trans (check_target p text _ _ check) (ih k u out run)

set_option maxHeartbeats 960000 in
theorem more_targets (p : Parser) (text) (xs : opens.OpenList) :
    Stays F p.tree p.stack p.result (opens.Parser.more_targets p text xs) := by
  intro q run ok
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied_targets (F := F)
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked_targets (F := F)
  rw [opens.Parser.more_targets] at run
  obtain ⟨_,answer,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  have mid := ok.move (put write (fun _ => last ok answer))
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  case' true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      have next := plan (F := F) _ _ _ run
      exact next mid
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have copy := c0
    have check := v1
  case' false =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case' false =>
      have copy := c11
      have check := v12
    case' true =>
      obtain ⟨eof,_,run⟩ := returned run
      cases eof
      case' true =>
        have copy := c2
        have check := v3
      case' false =>
        obtain ⟨close,_,run⟩ := returned run
        cases close
        case' true =>
          have copy := c4
          have check := v5
        case' false =>
          obtain ⟨semi,_,run⟩ := returned run
          cases semi
          case' true =>
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨⟨_,_⟩,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            have copy := c6
            have check := v7
          case' false =>
            obtain ⟨⟨_,_⟩,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            have copy := c9
            have check := v10
  all_goals
    obtain ⟨scope,_,run⟩ := returned run
    obtain ⟨start,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_,_,_⟩,transfer,run⟩ := returned run
    have normalized := copy xs.items scope.opens 0#usize _ _ _ _ _ _ _ transfer
    obtain ⟨⟨_,_,_,_,_,_⟩,inspect,run⟩ := returned run
    have checked := check text scope.opens start _ _ inspect
    have final := checked (normalized mid)
    obtain ⟨group,_,run⟩ := returned run
    cases group
    · cases Result.ok_injective run;exact final
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact final

end RustM4.Configured.SourceScheduledResolution.Aside.Pass
