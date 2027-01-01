import Proofs.M4.SourceWrittenSurveyVisit
import Proofs.M4.SourceRecordingGood

/-! The two stacks of the walker. One is read from the execution, and
the other describes the consumers on a graph that extends it. They agree
on node positions even when a role or an argument slot differs. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel RustM2 Ownership SourceChoosing
open SourceScheduledSettlement (finishes)
open SourceAnswering (stack_pushed)
open SourceRecording (Longer prefix_read children_grow)

/-- The old terms and their lists still exist, and role queries have all
the addresses that they need on each graph. -/
structure View (g : graph.Graph) (r : Roles.References) (h : graph.Graph) (t : Roles.References) : Prop where
  more : Longer g h
  before : ∀ {i : graph.Node}, i.val < g.nodes.val.length → Roles.Present g r i
  after : ∀ {i : graph.Node}, i.val < g.nodes.val.length → Roles.Present h t i

variable {g h : graph.Graph} {r t : Roles.References} {n : graph.Node} {R : graph.Node → Prop}
  {xs : Roles.Jobs} {k b : Nat} {f : Roles.Inputs} {c d : signature.Selection}

/-- Leave one unit of headroom for every remaining step. A dot call
may start a list at logical position one. -/
private def Slack (b : Nat) (xs : Roles.Jobs) : Prop :=
  ∀ r i a, signature.roles.Step.Slot r i a ∈ xs → a.index.val + b ≤ Usize.max

private theorem Slack.less {j : Nat} (old : Slack b xs) (le : j ≤ b) : Slack j xs :=
  fun l i a mem => (Nat.add_le_add_left le _).trans (old l i a mem)

private theorem edge_start (g r f n x y rows e) :
    (Roles.edge g r f n x y rows e).args.index.val ≤ 1 := by
  unfold Roles.edge
  repeat' first | split | simp [Roles.extend,Roles.neutral,Roles.quiet]

private theorem spawned (v : View g r h t) (f : Roles.Inputs) (a : signature.Role)
    (tree : Tree g r.map R k n) (more : Todo g r.map R b xs)
    (small : 4*k+b ≤ Usize.max) (free : Slack (4*k-1+b) xs) :
    ∃ e, g.nodes.val[n.val]? = some e ∧ ∃ j, Roles.Connected h t e.term ∧
      j + 2 ≤ 4*k+b ∧ Todo g r.map R j (Roles.spawn h t f n a e.term ++ xs) ∧
      Slack j (Roles.spawn h t f n a e.term ++ xs) := by
  obtain ⟨e,es,p,read,parts,trees,size⟩ := tree.parts
  refine ⟨e,read,?_⟩
  cases term : e.term
  case Grace inner _ _ =>
    simp only [term,children,Option.some.injEq] at parts
    subst parts
    obtain ⟨w,z,head,tail,sum⟩ := trees.uncons
    have := head.pos
    refine ⟨_,trivial,?_,.visit (q := 4*w-1) head (by omega) more,?_⟩
    · omega
    · intro r i a mem
      exact free.less (by omega) r i a (by simpa [Roles.spawn] using mem)
  case Call fn args =>
    simp only [term,children,Option.map_eq_some_iff] at parts
    obtain ⟨l,list,rfl⟩ := parts
    simp only [List.map_cons,arguments_fst] at trees
    obtain ⟨w,z,head,tail,sum⟩ := trees.uncons
    have := head.pos
    refine ⟨_,v.after head.kept.1,?_,.visit (q := 4*w-1) head (by omega)
      (.slot list (by simpa using tail) more),?_⟩
    · omega
    · intro r i a mem
      simp only [Roles.spawn,List.cons_append,List.nil_append,List.mem_cons,
        signature.roles.Step.Slot.injEq,reduceCtorEq,false_or] at mem
      rcases mem with ⟨rfl,rfl,rfl⟩ | mem
      · simp only [Roles.args]; simp; omega
      exact free.less (by omega) r i a mem
  case Dot receiver member caller args fallback =>
    have shape : ∃ a₁ a₂ a₃, Tree g r.map R a₁ receiver ∧ Tree g r.map R a₂ fallback ∧ a₁ + a₂ + a₃ = p ∧
        ∀ i, args = some i → ∃ w, g.rows.val[i.val]? = some w ∧ Trees g r.map R a₃ w.val := by
      cases args with
      | none =>
        simp only [term,children,Option.some.injEq] at parts
        subst parts
        obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
        obtain ⟨a',z',head',_,sum'⟩ := tail.uncons
        exact ⟨a,a',z',head,head',by omega,by simp⟩
      | some i =>
        simp only [term,children,Option.map_eq_some_iff] at parts
        obtain ⟨l,list,rfl⟩ := parts
        simp only [List.map_cons,arguments_fst] at trees
        obtain ⟨a,z,head,tail,sum⟩ := trees.uncons
        obtain ⟨a',z',head',tail',sum'⟩ := tail.uncons
        exact ⟨a,a',z',head,head',by omega,by rintro _ ⟨⟩; exact ⟨l,list,tail'⟩⟩
    obtain ⟨a₁,a₂,a₃,left,right,sum,rest⟩ := shape
    have pos₁ := left.pos
    have pos₂ := right.pos
    let choice := Roles.edge h t f n receiver fallback args
      ((h.nodes.val[receiver.val]?.map graph.Expression.term).getD .Hole)
    obtain ⟨j,le,plan⟩ : ∃ j, j ≤ 1+4*a₃+b ∧
        Todo g r.map R j (Roles.rest args choice.args ++ xs) := by
      cases args with
      | none => exact ⟨b,by omega,more⟩
      | some i =>
        obtain ⟨l,list,tail⟩ := rest i rfl
        exact ⟨1+4*a₃+b,le_rfl,.slot list (by simpa using tail) more⟩
    refine ⟨_,⟨v.after left.kept.1,v.after right.kept.1,?_⟩,?_,
      .visit (q := 4*a₁-1) left (by omega) (.visit (q := 4*a₂-1) right (by omega) plan),?_⟩
    · intro i hit
      obtain ⟨l,list,_⟩ := rest i hit
      exact ⟨l,v.more.rows _ _ not_false list⟩
    · omega
    · intro r i a mem
      simp only [Roles.spawn,List.cons_append,List.mem_cons,reduceCtorEq,false_or,List.mem_append] at mem
      rcases mem with here | later
      · cases args with
        | none => cases here
        | some _ =>
          simp only [Roles.rest,List.mem_singleton,signature.roles.Step.Slot.injEq] at here
          obtain ⟨rfl,rfl,rfl⟩ := here
          exact Nat.le_trans (Nat.add_le_add_right (edge_start ..) _) (by omega)
      exact free.less (by omega) r i a later
  case Capture | List | Select | Spread | Unary | Binary | Comparison =>
    have := trees.length
    rw [List.length_map] at this
    refine ⟨_,trivial,?_,.children read parts (by omega) (by simpa using trees) more,?_⟩
    · omega
    · intro r i a mem
      exact free.less (by omega) r i a (by simpa [Roles.spawn] using mem)
  all_goals exact ⟨b,trivial,by omega,more,free.less (by omega)⟩

/-- A list of actual visits. At each touched position the stored use is
one of the visits to that position. Untouched positions retain their
entire use record. -/
structure Stamps (g : graph.Graph) (r : Roles.References)
    (c d : signature.Selection) (ys : List Roles.Read) : Prop where
  size : d.system.uses.val.length = c.system.uses.val.length
  low : ∀ i ∈ ys.map Prod.fst, i.val < g.nodes.val.length
  mark : ∀ i ∈ ys.map Prod.fst, ∃ a x, (i,a) ∈ ys ∧ d.system.uses.val[i.val]? = some x ∧ Mark g r i a x
  kept : ∀ i : graph.Node, i ∉ ys.map Prod.fst → d.system.uses.val[i.val]? = c.system.uses.val[i.val]?

theorem Stamps.refl (c) : Stamps g r c c [] :=
  ⟨rfl,by simp,by simp,by simp⟩

theorem Stamps.append {z : signature.Selection} {ys zs}
    (a : Stamps g r c d ys) (b : Stamps g r d z zs) : Stamps g r c z (ys ++ zs) := by
  refine ⟨b.size.trans a.size,?_,?_,?_⟩ <;> simp only [List.map_append,List.mem_append]
  · rintro i (hit | hit)
    · exact a.low i hit
    exact b.low i hit
  · intro i hit
    by_cases last : i ∈ zs.map Prod.fst
    · obtain ⟨m,x,mem,read,ok⟩ := b.mark i last
      exact ⟨m,x,.inr mem,read,ok⟩
    obtain ⟨m,x,mem,read,ok⟩ := a.mark i (hit.resolve_right last)
    exact ⟨m,x,.inl mem,(b.kept i last).trans read,ok⟩
  · intro i miss
    exact (b.kept i (fun hit => miss (.inr hit))).trans (a.kept i fun hit => miss (.inl hit))

theorem Stamps.one {a x} (ok : Mark g r n a x)
    (write : d.system.uses.val = c.system.uses.val.set n.val x)
    (low : n.val < g.nodes.val.length) (size : c.system.uses.val.length = g.nodes.val.length) :
    Stamps g r c d [(n,a)] := by
  have fit : n.val < c.system.uses.val.length := by rwa [size]
  refine ⟨by rw [write,List.length_set],by simpa using low,?_,?_⟩
  · simp only [List.map_cons,List.map_nil,List.mem_singleton]
    rintro i rfl
    exact ⟨a,x,rfl,by simp [write,fit],ok⟩
  · simp only [List.map_cons,List.map_nil,List.mem_singleton]
    intro i miss
    rw [write,List.getElem?_set_ne (show n.val ≠ i.val from fun e => miss (UScalar.eq_of_val_eq e.symm))]

private theorem walk_loop (v : View g r h t) (f : Roles.Inputs) (b : Nat) :
    ∀ (c : signature.Selection) (xs : Roles.Jobs) (p : walk.Pending Roles.Step)
      (l : alloc.vec.Vec graph.Node) (m : budget.Meter) {d o u},
      Todo g r.map R b xs → Matches p xs → Slack b xs → b + 3 ≤ Usize.max →
      c.system.uses.val.length = g.nodes.val.length →
      signature.roles.Selection.walk_loop p c g r.scopes r.facts r.map l m = .ok (d,o,u) →
      Kin c d ∧ ∃ zs ys, Roles.Path h t f xs zs ∧ Stamps g r c d ys ∧
        ys.map Prod.fst = zs.map Prod.fst ∧ o.val = l.val ++ zs.map Prod.fst := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rintro c xs p l m d o u todo ⟨ys,stack,eq⟩ slack space size run
    rw [signature.roles.Selection.walk_loop.eq_def] at run
    cases todo with
    | nil =>
      simp only [List.map_nil,List.map_eq_nil_iff] at eq
      subst ys
      rw [Stack.nil stack,bind_ok] at run
      cases Result.ok_injective run
      exact ⟨.refl _,[],[],.done,.refl _,rfl,by simp⟩
    | @visit n a w cost b rest tree price more =>
      obtain _ | ⟨y,ys⟩ := ys
      · cases eq
      cases y <;> simp only [List.map_cons,shape,List.cons.injEq,reduceCtorEq,
        signature.roles.Step.Visit.injEq,and_true,false_and] at eq
      rename_i mode
      obtain ⟨rfl,eq⟩ := eq
      obtain ⟨p1,pop,tail⟩ := Stack.pop stack
      rw [pop,bind_ok] at run
      obtain ⟨l1,push,run⟩ := returned run
      obtain ⟨⟨d1,p2,m1⟩,call,run⟩ := returned run
      obtain ⟨e,read,j,links,le,plan,free⟩ := spawned v f a tree more (by omega) (by
        intro r i a mem
        exact slack.less (by omega) r i a (.tail _ mem))
      have low := tree.kept.1
      obtain ⟨kin,⟨x,ok,write⟩,zs,full,same⟩ := visit read (v.before low) tail call h t f a
      have step := Stamps.one ok write low size
      obtain ⟨kept,us,vs,path,marks,order,endAt⟩ :=
        ih j (by omega) d1 _ p2 l1 m1 plan ⟨zs,full,by simpa only [List.map_append,eq] using same⟩
          free (by omega) (step.size.trans size) run
      refine ⟨kin.trans kept,_,_,.visit (v.after low) (prefix_read v.more.nodes read) links
        (by have := more.length; omega) path,step.append marks,?_,?_⟩
      · simp [order]
      · simp [endAt,SourceSelecting.pushed_list push]
    | @children n e es i a b rest read parts small trees more =>
      obtain _ | ⟨y,ys⟩ := ys
      · cases eq
      cases y <;> simp only [List.map_cons,shape,List.cons.injEq,reduceCtorEq,
        signature.roles.Step.Children.injEq,false_and] at eq
      obtain ⟨⟨rfl,rfl⟩,eq⟩ := eq
      obtain ⟨p1,pop,tail⟩ := Stack.pop stack
      rw [pop,bind_ok] at run
      simp only [uncurry_apply_pair,(Admit.expr_iff ..).mpr read,bind_ok] at run
      obtain ⟨x,go,run⟩ := returned run
      obtain ⟨_,act,same⟩ := finishes (child_runs parts _)
      cases Result.ok_injective (act.symm.trans go)
      have found := prefix_read v.more.nodes read
      have edges := children_grow v.more (fun _ _ => not_false) parts
      have free : Slack (1+4*a+b) rest := fun r i a mem => slack r i a (.tail _ mem)
      cases x with
      | none =>
        obtain ⟨kept,us,vs,path,marks,order,endAt⟩ :=
          ih b (by omega) c _ p1 l m more ⟨ys,tail,eq⟩ (free.less (by omega)) (by omega) size run
        refine ⟨kept,us,vs,.lastChild found edges ?_ path,marks,order,endAt⟩
        simpa using same.symm
      | some x =>
        obtain ⟨child,k⟩ := x
        obtain ⟨edge,hit,first⟩ := Option.map_eq_some_iff.mp
          (by simpa only [List.getElem?_map,Option.map_some] using same.symm :
            es[_]?.map Prod.fst = some child)
        have low := (List.getElem?_eq_some_iff.mp hit).choose
        have next := follows _ low small
        rw [List.drop_eq_getElem_cons (by simpa using low),List.getElem_map,
          (List.getElem?_eq_some_iff.mp hit).choose_spec,first] at trees
        obtain ⟨a₁,a₂,head,tailTrees,sum⟩ := trees.uncons
        have pos := head.pos
        simp only [lift,bind_ok,uncurry_apply_pair] at run
        obtain ⟨_,one,run⟩ := returned run
        obtain ⟨_,two,run⟩ := returned run
        have plan : Todo g r.map R (1+4*a₂+b) (.Children _ _::rest) :=
          .children read parts small (by rw [next]; exact tailTrees) more
        obtain ⟨kept,us,vs,path,marks,order,endAt⟩ :=
          ih (4*a₁-1+(1+4*a₂+b)) (by omega) c _ _ l m
            (.visit (role := .Value) head (by omega) plan)
            ⟨_,stack_pushed (stack_pushed tail one) two,by simp [shape,eq]⟩
            (by intro r i a mem; exact free.less (by omega) r i a (by simpa using mem)) (by omega) size run
        rw [← first] at path
        exact ⟨kept,us,vs,.child found edges hit next (by have := more.length; omega) path,marks,order,endAt⟩
    | @slot list w i arg a b rest read trees more =>
      obtain _ | ⟨y,ys⟩ := ys
      · cases eq
      cases y <;> simp only [List.map_cons,shape,List.cons.injEq,reduceCtorEq,
        signature.roles.Step.Slot.injEq,and_true,false_and] at eq
      rename_i row j old
      obtain ⟨⟨rfl,rfl⟩,eq⟩ := eq
      obtain ⟨p1,pop,tail⟩ := Stack.pop stack
      rw [pop,bind_ok] at run
      obtain ⟨_,get,run⟩ := returned run
      obtain ⟨_,act,_,atList,same⟩ := finishes (rows_low (List.getElem?_eq_some_iff.mp read).choose)
      cases Result.ok_injective (act.symm.trans get)
      cases Option.some.inj (read.symm.trans atList)
      simp only [fetch,same,bind_ok] at run
      have found := v.more.rows _ _ not_false read
      have free : Slack (1+4*a+b) rest := fun r i a mem => slack r i a (.tail _ mem)
      cases hit : w.val[j.val]? with
      | none =>
        rw [hit] at run
        obtain ⟨kept,us,vs,path,marks,order,endAt⟩ :=
          ih b (by omega) c _ p1 l m more ⟨ys,tail,eq⟩ (free.less (by omega)) (by omega) size run
        exact ⟨kept,us,vs,.lastArg found hit path,marks,order,endAt⟩
      | some n =>
        rw [hit] at run
        have low := (List.getElem?_eq_some_iff.mp hit).choose
        have next := follows _ low w.property
        rw [List.drop_eq_getElem_cons low,(List.getElem?_eq_some_iff.mp hit).choose_spec] at trees
        obtain ⟨a₁,a₂,head,tailTrees,sum⟩ := trees.uncons
        have pos := head.pos
        obtain ⟨e,atN,_⟩ := head.known
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨mode,_,run⟩ := returned run
        obtain ⟨⟨d1,m1,known⟩,ask,run⟩ := returned run
        have kept : d1 = {c with gates := d1.gates} := by
          cases know : old.known with
          | false =>
            simp only [know] at ask
            cases Result.ok_injective ask
            rfl
          | true =>
            simp only [know] at ask
            obtain ⟨⟨_,_,_⟩,deep,ask⟩ := returned ask
            cases Result.ok_injective ask
            exact slot_cache deep
        simp only [lift,bind_ok,uncurry_apply_pair] at run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,one,run⟩ := returned run
        obtain ⟨_,two,run⟩ := returned run
        have bound := slack _ _ _ List.mem_cons_self
        have index := follows arg.index (n := Usize.max) (by omega) le_rfl
        let slot := Roles.nextSlot h t f arg n e.term (core.num.Usize.saturating_add arg.index 1#usize)
        have plan : Todo g r.map R (1+4*a₂+b) (.Slot _ _ slot::rest) :=
          .slot read (by rw [next]; exact tailTrees) more
        have smaller : 4*a₁-1+(1+4*a₂+b) < 1+4*a+b := by omega
        obtain ⟨kin,us,vs,path,marks,order,endAt⟩ :=
          ih _ smaller d1 _ _ l m1
            (.visit (role := Roles.argument arg.kind arg.index.val arg.known arg.guard) head (by omega) plan)
            ⟨_,stack_pushed (stack_pushed tail one) two,by simp [shape,eq]⟩
            (by
              intro r i a mem
              simp only [List.mem_cons,reduceCtorEq,false_or,signature.roles.Step.Slot.injEq] at mem
              rcases mem with ⟨rfl,rfl,rfl⟩ | mem
              · dsimp only [slot,Roles.nextSlot]; omega
              exact free.less smaller.le r i a mem) (by omega) (by rw [kept]; exact size) run
        refine ⟨Kin.trans (show Kin c d1 by unfold Kin; rw [kept]) kin,us,vs,
          .arg found hit next index (prefix_read v.more.nodes atN) (v.after head.kept.1)
            (by have := more.length; omega) path,?_,order,endAt⟩
        rw [kept] at marks
        exact ⟨marks.size,marks.low,marks.mark,marks.kept⟩

/-- An actual traversal of one detected occurrence induces an ordered path
on the extended graph for every assignment of the consumer inputs. -/
theorem walk_row (v : View g r h t) (f : Roles.Inputs) (a : signature.Role)
    {l o m u mode} (tree : Tree g r.map R k n) (small : 4*k+3 ≤ Usize.max)
    (size : c.system.uses.val.length = g.nodes.val.length)
    (run : signature.roles.Selection.walk c g r (n,mode) l m = .ok (d,o,u)) :
    Kin c d ∧ ∃ zs ys, Roles.Path h t f [.Visit n a] zs ∧ Stamps g r c d ys ∧
        ys.map Prod.fst = zs.map Prod.fst ∧ o.val = l.val ++ zs.map Prod.fst := by
  have pos := tree.pos
  obtain ⟨p,start,empty⟩ := Stack.fresh Roles.Step
  unfold signature.roles.Selection.walk at run
  rw [start,bind_ok] at run
  obtain ⟨_,push,run⟩ := returned run
  exact walk_loop v f (4*k-1+0) c _ _ l m (.visit tree (by omega) .nil)
    ⟨_,stack_pushed empty push,rfl⟩ (by simp [Slack]) (by omega) size run

end RustM4.Configured.SourceWrittenSurvey
