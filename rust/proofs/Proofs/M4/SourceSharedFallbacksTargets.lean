import Proofs.M4.ArgumentSteps
import Proofs.M4.SourceScheduledResolutionAsideOpens
import Proofs.M4.SourceSharedFallbacksEdits

/-! A corrected open target is a second dot over the name of a parsed one.
The path to its root is read first and then built again from the root up.
Each new receiver counts as the receiver that the parsed dot has, so the
choice for the name still fits. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root declarations

variable {p q : Parser} {h : Cell} {n m : raw.Node} {c t : List Cell}

/-! ## Paths -/

/-- Dots from the last one up. Each has a receiver like the one before it. -/
private def Steps (c : List Cell) : List Nat → Nat → Prop
  | [],_ => True
  | d :: ds,n => (∃ r f, c[d]? = some (.dot r f) ∧ origin c r = origin c n) ∧ Steps c ds d

private theorem Steps.swap {ds : List Nat} {n m : Nat} (old : Steps c ds n)
    (same : origin c n = origin c m) : Steps c ds m := by
  cases ds with
  | nil => trivial
  | cons => exact ⟨same ▸ old.1,old.2⟩

private theorem Steps.later {K} (fine : Fine K c) {ds : List Nat} : ∀ {n : Nat}, n < c.length →
    Steps c ds n → Steps (c ++ t) ds n := by
  induction ds with
  | nil => exact fun _ _ => trivial
  | cons d ds ih =>
    rintro n low ⟨⟨r,f,read,same⟩,rest⟩
    have here := (List.getElem?_eq_some_iff.mp read).choose
    have dot : Sound K c (.dot r f) := fine.each _ (List.mem_of_getElem? read)
    exact ⟨⟨r,f,(List.getElem?_append_left here).trans read,
      by rw [fine.origin_append dot.1,fine.origin_append low,same]⟩,ih here rest⟩

private theorem form_at {a : raw.Tree} {e : raw.Expr} (read : raw.Tree.expr a n = .ok e) :
    (forms a)[n.val]? = some (ofForm e.form) := by
  simp [forms,SourceScheduledResolution.Aside.read read]

private theorem noticed {reason} (run : opens.Parser.open_error p reason n = .ok q) :
    q.tree = p.tree ∧ q.stack = p.stack :=
  have same := SourceScheduledResolution.Aside.Pass.marked run
  ⟨same.1,same.2.1⟩

/-- Without its mark a name is the same name and a receiver the same receiver. -/
private theorem ungrace (run : opens.Parser.ungrace p n = .ok (m,q)) :
    q.tree = p.tree ∧ q.stack = p.stack ∧ ∀ K, Fine K (forms p.tree) →
      m.val < (forms p.tree).length ∧ bare (forms p.tree) m.val = bare (forms p.tree) n.val ∧
        origin (forms p.tree) m.val = origin (forms p.tree) n.val := by
  rw [opens.Parser.ungrace] at run
  obtain ⟨e,get,run⟩ := returned run
  have cell := form_at get
  cases form : e.form <;> rw [form] at run cell
  case Grace =>
    obtain ⟨_,notice,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨(noticed notice).1,(noticed notice).2,fun K fine => ?_⟩
    have inner : (forms p.tree)[m.val]? = some .other := fine.each _ (List.mem_of_getElem? cell)
    exact ⟨(List.getElem?_eq_some_iff.mp inner).choose,by simp [bare,inner,cell,ofForm],
      by simp [origin,bare,inner,cell,ofForm]⟩
  all_goals
    cases Result.ok_injective run
    exact ⟨rfl,rfl,fun _ _ => ⟨(List.getElem?_eq_some_iff.mp cell).choose,rfl,rfl⟩⟩

private def upward (path : alloc.vec.Vec raw.Node) : List Nat := (path.val.map (·.val)).reverse

/-- The way to the root changes neither the tree nor the stack. -/
private def Rooted (p : Parser) (path : alloc.vec.Vec raw.Node) (n : raw.Node)
    (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude × Declarations ×
      katlang_kernel.parser.Stack × Option raw.Node × alloc.vec.Vec raw.Node × raw.Node) : Prop :=
  out.2.1 = p.tree ∧ out.2.2.2.2.1 = p.stack ∧ (Steps (forms p.tree) (upward path) n.val →
    Steps (forms p.tree) (upward out.2.2.2.2.2.2.1) out.2.2.2.2.2.2.2.val)

private theorem to_root : ∀ (p : Parser) path n,
    Returns (Rooted p path n) (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Returns (Rooted p path n) (loop p path n))
  · frame_admissible
  intro loop ih p path n out run
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  have cell := form_at get
  cases form : e.form <;> rw [form] at run cell
  case Dot =>
    obtain ⟨u,note,run⟩ := returned run
    obtain ⟨more,push,run⟩ := returned run
    have same : u.tree = p.tree ∧ u.stack = p.stack := by
      split at note
      · exact noticed note
      cases Result.ok_injective note
      exact ⟨rfl,rfl⟩
    obtain ⟨tree,stack,steps⟩ := ih u _ _ out run
    rw [same.1,upward,Host.pushedAny push,List.map_append,List.reverse_append] at steps
    exact ⟨tree.trans same.1,stack.trans same.2,fun old => steps ⟨⟨_,_,cell,rfl⟩,old⟩⟩
  all_goals
    cases Result.ok_injective run
    exact ⟨rfl,rfl,id⟩

/-- The way back stores one dot for every step. -/
private theorem from_root (path) : ∀ (p : Parser) n i,
    Returns (fun out => n.val < (forms p.tree).length →
      Steps (forms p.tree) ((path.val.take i.val).map (·.val)).reverse n.val →
        Moves h p.tree p.stack out.2.tree out.2.stack)
      (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i,
      Returns (fun out => n.val < (forms p.tree).length →
        Steps (forms p.tree) ((path.val.take i.val).map (·.val)).reverse n.val →
          Moves h p.tree p.stack out.2.tree out.2.stack) (loop p n i))
  · frame_admissible
  intro loop ih p n i out run low steps old
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact old
  next more =>
  obtain ⟨j,before,run⟩ := returned run
  obtain ⟨o,get,run⟩ := returned run
  have index : i.val = j.val+1 := by
    cases Result.ok_injective before
    exact Ownership.step_one (by simpa using more)
  cases o with
  | none => simp at run
  | some d =>
  have item : path.val[j.val]? = some d := by
    simpa only [fetch,RustM2.deref_val,Result.ok.injEq] using get
  obtain ⟨e,read,run⟩ := returned run
  have cell := form_at read
  rw [index,List.take_add_one,item,Option.toList_some,List.map_append,List.reverse_append] at steps
  obtain ⟨⟨r,f,dot,same⟩,rest⟩ := steps
  cases form : e.form <;> rw [form] at run cell
  case Dot r' _ _ f' =>
    cases Option.some.inj (cell.symm.trans dot)
    obtain ⟨⟨k,v⟩,strip,run⟩ := returned run
    obtain ⟨⟨target,b⟩,make,run⟩ := returned run
    obtain ⟨tree,stack,kept⟩ := ungrace strip
    obtain ⟨place,cells⟩ := emitted make
    rw [tree] at place cells
    obtain ⟨K,_,fine,_⟩ := id old
    obtain ⟨below,key,_⟩ := kept K fine
    have here := (List.getElem?_eq_some_iff.mp dot).choose
    refine ih {v with tree := b} target j out run ?_ ?_ ?_
    · change _ < (forms b).length
      rw [cells,place]
      simp
    · change Steps (forms b) _ _
      rw [cells]
      refine (Steps.later fine here rest).swap ?_
      rw [fine.origin_append here,place]
      simp [origin,dot,ofForm,bare_append below,key]
    change Held h b v.stack
    rw [stack]
    refine old.grow cells fun K fine _ x mem => ?_
    have known : Sound K (forms p.tree) (.dot r'.val f'.val) :=
      fine.each _ (List.mem_of_getElem? dot)
    cases List.mem_singleton.mp mem
    exact fine.later ⟨low,below,by rw [← same,known.2.2,key]⟩
  all_goals simp at run

private theorem normalize_open {n} :
    Stays h (opens.Parser.normalize_open p n) p.tree p.stack := by
  intro out run old
  unfold opens.Parser.normalize_open at run
  obtain ⟨⟨r,t,v,d,s,o,path,root⟩,down,next⟩ := returned run
  obtain ⟨⟨target,q⟩,strip,last⟩ := returned next
  obtain ⟨tree,stack,steps⟩ := to_root p _ _ _ down
  obtain ⟨tree',stack',kept⟩ := ungrace strip
  have climb := from_root (h := h) path q target _ out last
  dsimp only at tree stack tree' stack' kept steps
  rw [tree',stack',tree,stack] at climb
  rw [tree] at kept
  obtain ⟨K,_,fine,_⟩ := id old
  obtain ⟨low,_,same⟩ := kept K fine
  refine climb low ?_ old
  rw [show path.val.take (alloc.vec.Vec.len path).val = path.val from
    List.take_of_length_le (by simp)]
  exact (steps trivial).swap same.symm

/-! ## Targets -/

private theorem open_error {reason n} :
    Stays h (opens.Parser.open_error p reason n) p.tree p.stack := by
  unfold opens.Parser.open_error
  shared_walk []

private theorem last_receiver (p : Parser) : ∀ i,
    Stays h (opens.Parser.check_target_loop p i) p.tree p.stack := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays h (loop i) p.tree p.stack)
  · frame_admissible
  intro loop ih i
  dsimp only
  shared_walk [ih]

private theorem check_target {text n} :
    Stays h (opens.Parser.check_target p text n) p.tree p.stack := by
  unfold opens.Parser.check_target
  shared_walk [last_receiver,open_error]

theorem open_target {xs} : Stays h (opens.Parser.open_target p xs) p.tree p.stack := by
  unfold opens.Parser.open_target
  shared_walk [then_text,yield_node]

theorem begin_open {scope} : Stays h (opens.Parser.begin_open p scope) p.tree p.stack := by
  unfold opens.Parser.begin_open
  shared_walk []

private abbrev Copies (h : Cell) (f : Usize → reader.Reader → raw.Tree →
    alloc.vec.Vec decimal.Magnitude → Declarations → katlang_kernel.parser.Stack →
    Option raw.Node → raw.Bundle → raw.Bundle → Result ParserRoom.Safe.Components) :=
  ∀ b dest i r t v c s o, Stays h (f i r t v c s o b dest) t s

/-- The walk through one extracted copy of the rewriting loop. -/
local macro "copies" rule:ident : tactic => `(tactic| (
  intro b dest
  apply $rule:ident b dest (motive := fun loop => ∀ i r t v c s o, Stays h (loop i r t v c s o) t s)
  · frame_admissible
  intro loop ih i r t v c s o
  dsimp only
  shared_walk [ih,normalize_open]))

private theorem copied :
    Copies h opens.Parser.more_targets_loop0 ∧ Copies h opens.Parser.more_targets_loop2 ∧
    Copies h opens.Parser.more_targets_loop4 ∧ Copies h opens.Parser.more_targets_loop6 ∧
    Copies h opens.Parser.more_targets_loop9 ∧ Copies h opens.Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · copies opens.Parser.more_targets_loop0.fixpoint_induct
  · copies opens.Parser.more_targets_loop2.fixpoint_induct
  · copies opens.Parser.more_targets_loop4.fixpoint_induct
  · copies opens.Parser.more_targets_loop6.fixpoint_induct
  · copies opens.Parser.more_targets_loop9.fixpoint_induct
  · copies opens.Parser.more_targets_loop11.fixpoint_induct

private abbrev Checks (h : Cell) (f : Usize → Parser → Slice U16 → raw.Bundle →
    Result ParserRoom.Safe.Components) :=
  ∀ text dest j (p : Parser), Stays h (f j p text dest) p.tree p.stack

/-- The walk through one extracted copy of the checking loop. -/
local macro "checks" rule:ident : tactic => `(tactic| (
  intro text dest
  apply $rule:ident text dest (motive := fun loop => ∀ j p, Stays h (loop j p) p.tree p.stack)
  · frame_admissible
  intro loop ih j p
  dsimp only
  shared_walk [ih,check_target]))

private theorem checked :
    Checks h opens.Parser.more_targets_loop1 ∧ Checks h opens.Parser.more_targets_loop3 ∧
    Checks h opens.Parser.more_targets_loop5 ∧ Checks h opens.Parser.more_targets_loop7 ∧
    Checks h opens.Parser.more_targets_loop10 ∧ Checks h opens.Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · checks opens.Parser.more_targets_loop1.fixpoint_induct
  · checks opens.Parser.more_targets_loop3.fixpoint_induct
  · checks opens.Parser.more_targets_loop5.fixpoint_induct
  · checks opens.Parser.more_targets_loop7.fixpoint_induct
  · checks opens.Parser.more_targets_loop10.fixpoint_induct
  · checks opens.Parser.more_targets_loop12.fixpoint_induct

theorem more_targets {text} {xs : opens.OpenList} :
    Stays h (opens.Parser.more_targets p text xs) p.tree p.stack := by
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied (h := h)
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked (h := h)
  unfold opens.Parser.more_targets
  shared_walk [c0,c2,c4,c6,c9,c11,v1,v3,v5,v7,v10,v12]

end RustM4.Configured.SourceSharedFallbacks
