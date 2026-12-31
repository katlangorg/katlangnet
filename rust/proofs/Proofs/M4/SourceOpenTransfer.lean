import Proofs.M4.JournalOpen

/-! A further target only schedules its frame. Otherwise one of six
pairs of loops copies the finished list and then checks the copies.
A property of the cursor and the tree can follow the copies from one
stored item to the next, and the checks leave the last tree alone.
The first reader and the written forms are arbitrary. Reports only
add up, so a clean last reader was clean after every correction. -/

namespace RustM4.SourceAdmission.SourceOpenTransfer

open Aeneas.Std katlang_kernel parser parser.declarations ParserRoom Access.Root
open Journal (Clean stamp)

variable {p q : Parser} {i n : raw.Node}

/-- A report changes the reader and nothing else. -/
private theorem reported {reason} (run : opens.Parser.open_error p reason n = .ok q) :
    q = {p with input := q.input} := by
  rw [opens.Parser.open_error.eq_def] at run
  obtain ⟨e,_,run⟩ := returned run
  cases loc : e.span <;> rw [loc] at run <;>
    obtain ⟨_,_,run⟩ := returned run <;> cases Result.ok_injective run <;> rfl

private theorem ungrace (run : opens.Parser.ungrace p n = .ok (i,q)) :
    q = {p with input := q.input} := by
  rw [opens.Parser.ungrace.eq_def] at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Grace =>
    obtain ⟨_,report,run⟩ := returned run
    cases Result.ok_injective run
    exact reported report
  all_goals cases Result.ok_injective run; rfl

/-- Declarations, frames and the result. No correction writes them. -/
private def Rests (p : Parser) (d : Declarations) (s : parser.Stack) (o : Option raw.Node) :=
  d = p.declarations ∧ s = p.stack ∧ o = p.result

private theorem to_root : ∀ (p : Parser) path n,
    Returns (fun out => Rests p out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2.1)
      (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n,
      Returns (fun out => Rests p out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2.1) (loop p path n))
  · frame_admissible
  intro loop ih p path n out run
  dsimp only at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot receiver x args fallback =>
    obtain ⟨v,prepare,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have same : v = {p with input := v.input} := by
      cases args
      · cases Result.ok_injective prepare; rfl
      exact reported prepare
    have tail := ih v _ receiver out run
    rw [same] at tail
    exact tail
  all_goals cases Result.ok_injective run; exact ⟨rfl,rfl,rfl⟩

private theorem from_root (path) : ∀ (p : Parser) n k,
    Returns (fun out => Rests p out.2.declarations out.2.stack out.2.result)
      (opens.Parser.normalize_open_loop1 p path n k) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n k,
      Returns (fun out => Rests p out.2.declarations out.2.stack out.2.result) (loop p n k))
  · frame_admissible
  intro loop ih p n k out run
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · simp at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot =>
    obtain ⟨⟨_,v⟩,strip,run⟩ := returned run
    obtain ⟨⟨target,t⟩,_,run⟩ := returned run
    have tail := ih {v with tree := t} target _ out run
    rw [ungrace strip] at tail
    exact tail
  all_goals simp at run

private theorem normalized (run : opens.Parser.normalize_open p n = .ok (i,q)) :
    Rests p q.declarations q.stack q.result := by
  rw [opens.Parser.normalize_open.eq_def] at run
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,down,run⟩ := returned run
  obtain ⟨⟨_,u⟩,strip,up⟩ := returned run
  have low := to_root p _ n _ down
  have high := from_root _ u _ _ _ up
  rw [ungrace strip] at high
  exact ⟨high.1.trans low.1,high.2.1.trans low.2.1,high.2.2.trans low.2.2⟩

/-- Following the receivers returns every part of the parser as it was. -/
private theorem receiver (p : Parser) : ∀ n, Returns (fun out =>
    (⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2.1⟩ : Parser) = p)
      (opens.Parser.check_target_loop p n) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ n, Returns (fun out =>
      (⟨out.1,out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2.1,out.2.2.2.2.2.1⟩ : Parser) = p) (loop n))
  · frame_admissible
  intro loop ih n out run
  dsimp only at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot r x args fallback =>
    cases args
    · exact ih r out run
    cases Result.ok_injective run; rfl
  all_goals cases Result.ok_injective run; rfl

private theorem checked {text} (run : opens.Parser.check_target p text n = .ok q) :
    q = {p with input := q.input} := by
  rw [opens.Parser.check_target.eq_def] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,scan,next⟩ := returned run
  cases receiver p n _ scan
  obtain ⟨_,_,run⟩ := returned next
  obtain ⟨⟨_,capture⟩,_,run⟩ := returned run
  cases capture
  case true => exact reported run
  obtain ⟨plain,_,run⟩ := returned run
  cases plain
  case true => cases Result.ok_injective run; rfl
  obtain ⟨load,_,run⟩ := returned run
  cases load
  case true => cases Result.ok_injective run; rfl
  exact reported run

/-- `q` ends a copy of the items of `src` that began with `p` at `i`.
A property that survives each read, correction and write also holds at
the first missing item. `C` is any condition for a clean end. -/
private structure Copied (src dest : raw.Bundle) (i : Usize) (p q : Parser) : Prop where
  rests : Rests p q.declarations q.stack q.result
  clean : Clean (stamp q.input) → Clean (stamp p.input)
  visit : ∀ C : Prop, (C → Clean (stamp q.input)) →
    ∀ P : Usize → raw.Tree → Prop, P i p.tree →
      (∀ (j : Usize) (a z : Parser) (x y : raw.Node) (u : raw.Tree),
        P j a.tree → raw.Tree.item a.tree src j = .ok (some x) →
        opens.Parser.normalize_open a x = .ok (y,z) → (C → Clean (stamp z.input)) →
        raw.Tree.put z.tree dest y = .ok u → P (core.num.Usize.saturating_add j 1#usize) u) →
      ∃ j, P j q.tree ∧ raw.Tree.item q.tree src j = .ok none

private abbrev Into (src dest : raw.Bundle) (i : Usize) (p : Parser) (m : Result Safe.Components) :=
  Returns (fun out => Copied src dest i p (Safe.assembled out)) m

private def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → parser.Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result Safe.Components) :=
  ∀ src dest i r t v d s o, Into src dest i ⟨r,t,v,d,s,o⟩ (f i r t v d s o src dest)

private theorem copied_targets :
    Copies opens.Parser.more_targets_loop0 ∧
    Copies opens.Parser.more_targets_loop2 ∧
    Copies opens.Parser.more_targets_loop4 ∧
    Copies opens.Parser.more_targets_loop6 ∧
    Copies opens.Parser.more_targets_loop9 ∧
    Copies opens.Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro src dest
    first
    | apply opens.Parser.more_targets_loop0.fixpoint_induct src dest
        (motive := fun loop => ∀ i r t v d s o, Into src dest i ⟨r,t,v,d,s,o⟩ (loop i r t v d s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct src dest
        (motive := fun loop => ∀ i r t v d s o, Into src dest i ⟨r,t,v,d,s,o⟩ (loop i r t v d s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct src dest
        (motive := fun loop => ∀ i r t v d s o, Into src dest i ⟨r,t,v,d,s,o⟩ (loop i r t v d s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct src dest
        (motive := fun loop => ∀ i r t v d s o, Into src dest i ⟨r,t,v,d,s,o⟩ (loop i r t v d s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct src dest
        (motive := fun loop => ∀ i r t v d s o, Into src dest i ⟨r,t,v,d,s,o⟩ (loop i r t v d s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct src dest
        (motive := fun loop => ∀ i r t v d s o, Into src dest i ⟨r,t,v,d,s,o⟩ (loop i r t v d s o))
    · frame_admissible
    intro loop ih i r t v d s o out run
    dsimp only at run
    obtain ⟨item,read,run⟩ := returned run
    cases item
    · cases Result.ok_injective run
      exact ⟨⟨rfl,rfl,rfl⟩,id,fun _ _ _ start _ => ⟨i,start,read⟩⟩
    obtain ⟨⟨y,z⟩,correct,run⟩ := returned run
    obtain ⟨u,write,run⟩ := returned run
    obtain ⟨j,next,run⟩ := returned run
    cases Result.ok_injective next
    have tail := ih _ z.input u z.numbers z.declarations z.stack z.result out run
    obtain ⟨d1,s1,o1⟩ := normalized correct
    refine ⟨⟨tail.rests.1.trans d1,tail.rests.2.1.trans s1,tail.rests.2.2.trans o1⟩,fun ok =>
      (Journal.normalize_open _ _ _ correct).toPreserved.clean (tail.clean ok),?_⟩
    intro C ends P start step
    exact tail.visit C ends P
      (step i _ z _ y u start read correct (fun ok => tail.clean (ends ok)) write) step

/-- The checks return every part but the reader as it was. -/
private abbrev Reads (p : Parser) (m : Result Safe.Components) :=
  Returns (fun out => Safe.assembled out = {p with input := out.1} ∧
    (Clean (stamp out.1) → Clean (stamp p.input))) m

private def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result Safe.Components) :=
  ∀ text dest j (p : Parser), Reads p (f j p text dest)

private theorem checked_targets :
    Checks opens.Parser.more_targets_loop1 ∧
    Checks opens.Parser.more_targets_loop3 ∧
    Checks opens.Parser.more_targets_loop5 ∧
    Checks opens.Parser.more_targets_loop7 ∧
    Checks opens.Parser.more_targets_loop10 ∧
    Checks opens.Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro text dest
    first
    | apply opens.Parser.more_targets_loop1.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Reads p (loop j p))
    | apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Reads p (loop j p))
    | apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Reads p (loop j p))
    | apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Reads p (loop j p))
    | apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Reads p (loop j p))
    | apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Reads p (loop j p))
    · frame_admissible
    intro loop ih j p out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run; exact ⟨rfl,id⟩
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    obtain ⟨same,clean⟩ := ih k u out run
    rw [checked check] at same
    exact ⟨same,fun ok => (Journal.check_target p text _ _ check).toPreserved.clean (clean ok)⟩

end SourceOpenTransfer

open Aeneas.Std katlang_kernel parser parser.declarations ParserRoom.Journal

/-- The finished target enters the list first. Then either one frame for
the next target is pushed, or the whole list was copied to the open
bundle of its body. A property `P` that survives every successful read,
correction and write holds at the end of the copy, where the final tree
has no further item. A step may use that a clean final reader was clean
after each correction. -/
theorem source_open_transfer {p q : Parser} {text : Slice U16} {o : opens.OpenList}
    (call : opens.Parser.more_targets p text o = .ok q) :
    q.declarations = p.declarations ∧ q.result = p.result ∧
    ∃ n t, p.result = some n ∧ raw.Tree.put p.tree o.items n = .ok t ∧
      ((q.tree = t ∧
        katlang_kernel.parser.Stack.push p.stack (.Body (.Target o)) = .ok q.stack) ∨
       (q.stack = p.stack ∧ ∃ b, raw.Tree.scope t o.scope.body = .ok b ∧
        ∀ P : Usize → raw.Tree → Prop, P 0#usize t →
          (∀ (j : Usize) (a z : Parser) (x y : raw.Node) (u : raw.Tree),
            P j a.tree → raw.Tree.item a.tree o.items j = .ok (some x) →
            opens.Parser.normalize_open a x = .ok (y,z) →
            (Clean (stamp q.input) → Clean (stamp z.input)) →
            raw.Tree.put z.tree b.opens y = .ok u →
            P (core.num.Usize.saturating_add j 1#usize) u) →
          ∃ j, P j q.tree ∧ raw.Tree.item q.tree o.items j = .ok none)) := by
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := SourceOpenTransfer.copied_targets
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := SourceOpenTransfer.checked_targets
  rw [opens.Parser.more_targets.eq_def] at call
  obtain ⟨n,last,call⟩ := returned call
  have held : p.result = some n := by
    rw [Parser.last.eq_def] at last
    cases result : p.result <;> rw [result] at last
    · simp at last
    rw [Result.ok_injective last]
  obtain ⟨t,write,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨comma,_,call⟩ := returned call
  cases comma
  case' true =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨more,_,call⟩ := returned call
    cases more
    case true =>
      obtain ⟨_,push,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨rfl,rfl,n,t,held,write,.inl ⟨rfl,push⟩⟩
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    have copy := c0
    have check := v1
  case' false =>
    obtain ⟨same,_,call⟩ := returned call
    cases same
    case' false =>
      have copy := c11
      have check := v12
    case' true =>
      obtain ⟨eof,_,call⟩ := returned call
      cases eof
      case' true =>
        have copy := c2
        have check := v3
      case' false =>
        obtain ⟨close,_,call⟩ := returned call
        cases close
        case' true =>
          have copy := c4
          have check := v5
        case' false =>
          obtain ⟨semi,_,call⟩ := returned call
          cases semi
          case' true =>
            obtain ⟨_,_,call⟩ := returned call
            obtain ⟨⟨_,_⟩,_,call⟩ := returned call
            obtain ⟨_,_,call⟩ := returned call
            have copy := c6
            have check := v7
          case' false =>
            -- A report and the skipped stars only move the reader before the copy.
            obtain ⟨⟨_,_⟩,_,call⟩ := returned call
            obtain ⟨_,_,call⟩ := returned call
            obtain ⟨_,_,call⟩ := returned call
            obtain ⟨_,_,call⟩ := returned call
            have copy := c9
            have check := v10
  all_goals
    obtain ⟨b,scope,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,u,v,d,s,x⟩,transfer,call⟩ := returned call
    obtain ⟨⟨r,_,_,_,_,_⟩,inspect,call⟩ := returned call
    have moved := copy o.items b.opens 0#usize _ _ _ _ _ _ _ transfer
    obtain ⟨same,settled⟩ := check _ _ _ _ _ inspect
    cases same
    have finish : ∃ e, q = ⟨e,u,v,d,s,x⟩ ∧ (Clean (stamp e) → Clean (stamp r)) := by
      obtain ⟨group,_,call⟩ := returned call
      cases group
      · cases Result.ok_injective call; exact ⟨_,rfl,id⟩
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,report,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨_,rfl,(ParserRoom.Journal.error _ _ _ _ report).toPreserved.clean⟩
    obtain ⟨e,rfl,ends⟩ := finish
    exact ⟨moved.rests.1,moved.rests.2.2,n,t,held,write,.inr ⟨moved.rests.2.1,b,scope,
      moved.visit _ (settled ∘ ends)⟩⟩

end RustM4.SourceAdmission
