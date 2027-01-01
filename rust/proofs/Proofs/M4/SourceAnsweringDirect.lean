import Proofs.M4.SourceAnsweringSound
import Proofs.M4.SourceAnsweringDetect

/-! The direct namespace of a reference is a body which its row reaches, or the
reference itself. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {g : graph.Graph} {s : scope.Scopes} {W : World} {f x : Facts} {c d : Changes}
  {i : graph.Instance} {n row : graph.Node}

/-- The bodies that the remaining members of a row reach. -/
private def Goes (g : graph.Graph) (W : World) (D : graph.Instance → graph.Instance → Prop) :
    graph.Instance → List graph.Name → graph.Instance → Prop
  | b,[],c => b = c
  | b,w::ws,c => ∃ m p e, W.has false b w m ∧ g.members.val[m.val]? = some p ∧ D p.body e ∧
      Goes g W D e ws c

/-- From the node `n`, the remaining members `xs` end at the row. -/
private def Ends (g : graph.Graph) (W : World) (D : graph.Instance → graph.Instance → Prop)
    (i : graph.Instance) (row : graph.Node) (n : graph.Node) (xs : List graph.Name) : Prop :=
  ∀ b e c, Paths g W true false D i n b → D b e → Goes g W D e xs c →
    Reach g W true false D i row c

private theorem plainly : ∀ n, Returns (fun m => (∀ {D b}, Paths g W true false D i m b →
    Paths g W true false D i n b) ∧ ∀ e, g.nodes.val[m.val]? = some e →
      ∀ o l r, e.term ≠ .Grace o l r) («structure».plain_loop g n) := by
  apply «structure».plain_loop.fixpoint_induct g (motive := fun loop => ∀ n,
    Returns (fun m => (∀ {D b}, Paths g W true false D i m b → Paths g W true false D i n b) ∧
      ∀ e, g.nodes.val[m.val]? = some e → ∀ o l r, e.term ≠ .Grace o l r) (loop n))
  · frame_admissible
  intro loop ih n m run
  dsimp only at run
  obtain ⟨e,node,run⟩ := returned run
  have read := (Admit.expr_iff g n e).mp node
  split at run
  case h_8 o l r term =>
    obtain ⟨one,two⟩ := ih _ _ run
    exact ⟨fun path => .grace rfl read term (one path),two⟩
  all_goals
    rename_i term
    cases Result.ok_injective run
    refine ⟨fun path => path,fun e' same o l r grace => ?_⟩
    cases Option.some.inj (read.symm.trans same)
    rw [term] at grace
    cases grace

/-- Both copies of this loop push the members of a row. -/
local macro "pushes" : tactic => `(tactic| (
  intro loop ih st n xs h stack ends head t run
  dsimp only at run
  rw [queries.head_loop.eq_def] at head
  obtain ⟨e,node,run⟩ := returned run
  rw [node,bind_ok] at head
  have read := (Admit.expr_iff g n e).mp node
  split at run
  case h_13 r w k o f term =>
    rw [term] at head
    cases o with
    | some _ =>
      cases Result.ok_injective run
      cases Result.ok_injective head
      exact ⟨xs,stack,ends⟩
    | none =>
      obtain ⟨st1,push,run⟩ := returned run
      obtain ⟨m,plain,run⟩ := returned run
      simp only [↓reduceIte,plain,bind_ok] at head
      refine ih _ _ (w::xs) h (stack_pushed stack push) ?_ head _ run
      rintro b b' c path next ⟨q,p,b'',has,member,after,rest⟩
      exact ends _ _ _ (.step read term ((plainly _ _ plain).1 path) next has member) after rest
  all_goals
    rename_i term
    rw [term] at head
    cases Result.ok_injective run
    cases Result.ok_injective head
    exact ⟨xs,stack,ends⟩))

private theorem headed_loop0 {D} (row : graph.Node) : ∀ st n, ∀ xs h, Stack st xs →
    Ends g W D i row n xs → queries.head_loop g true n = .ok h →
      Returns (fun t => ∃ ys, Stack t ys ∧ Ends g W D i row h ys)
        (opens.Facts.direct_row_loop0 g st n) := by
  apply opens.Facts.direct_row_loop0.fixpoint_induct g (motive := fun loop => ∀ st n, ∀ xs h,
    Stack st xs → Ends g W D i row n xs → queries.head_loop g true n = .ok h →
      Returns (fun t => ∃ ys, Stack t ys ∧ Ends g W D i row h ys) (loop st n))
  · frame_admissible
  pushes

private theorem headed_loop2 {D} (row : graph.Node) : ∀ st n, ∀ xs h, Stack st xs →
    Ends g W D i row n xs → queries.head_loop g true n = .ok h →
      Returns (fun t => ∃ ys, Stack t ys ∧ Ends g W D i row h ys)
        (opens.Facts.direct_row_loop2 g st n) := by
  apply opens.Facts.direct_row_loop2.fixpoint_induct g (motive := fun loop => ∀ st n, ∀ xs h,
    Stack st xs → Ends g W D i row n xs → queries.head_loop g true n = .ok h →
      Returns (fun t => ∃ ys, Stack t ys ∧ Ends g W D i row h ys) (loop st n))
  · frame_admissible
  pushes

private theorem observed_value {b : graph.Instance} {v v' : Namespace}
    (run : Changes.observe c b v = .ok (v',d)) : v' = v := by
  unfold Changes.observe at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨b1,_,run⟩ := returned run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    rfl
  · cases Result.ok_injective run
    rfl

private theorem member_entry {b : graph.Instance} {w : graph.Name} {m : graph.Member}
    (good : Aligned s.properties) (run : scope.Scopes.member s b w = .ok (some m)) :
    Entry s.properties b w m := by
  obtain ⟨o,get,exactly⟩ := Ownership.indexed good b w
  unfold scope.Scopes.member at run
  rw [get,bind_ok] at run
  cases o with
  | none => cases Result.ok_injective run
  | some q =>
    cases Result.ok_injective run
    exact (exactly _).mp rfl

/-- Both copies of this loop follow the members of a row. -/
local macro "follows" good:ident same:ident : tactic => `(tactic| (
  intro loop ih st c last target wait current stopped xs stack stop go p run
  dsimp only at run
  obtain ⟨⟨o,st1⟩,pop,run⟩ := returned run
  rcases stack_popped stack pop with ⟨none_,empty,_⟩ | ⟨w,ys,some_,more,later⟩
  · subst none_ empty
    cases Result.ok_injective run
    intro c eq
    cases stopped with
    | true =>
      cases (stop rfl).symm.trans eq
      exact .inl rfl
    | false => exact .inr (go rfl c eq c rfl)
  subst some_ more
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  next yes => exact ih _ _ _ _ _ _ _ _ later stop (by simp [yes]) _ run
  next no =>
  cases current with
  | Known b =>
    obtain ⟨o,look,run⟩ := returned run
    cases o with
    | none => exact ih _ _ _ _ _ _ _ _ later (fun _ => rfl) (by simp) _ run
    | some m =>
      obtain ⟨q,member,run⟩ := returned run
      obtain ⟨a,sum,run⟩ := returned run
      obtain ⟨⟨v,c1⟩,see,run⟩ := returned run
      cases observed_value see
      refine ih _ _ _ _ _ _ _ _ later (fun yes => (no yes).elim) ?_ _ run
      intro un b' eq c rest
      refine go un b rfl c ⟨m,q,b',?_,(Admit.property_iff g m q).mp member,
        ⟨a,summary_iff.mp sum,eq⟩,rest⟩
      rw [← $same]
      exact .inr ⟨rfl,member_entry $good look⟩
  | Pending | Runtime | Value | Failure =>
    exact ih _ _ _ _ _ _ _ _ later (fun yes => (no yes).elim) (by simp) _ run))

private theorem popped3 {R : graph.Instance → Prop} (good : Aligned s.properties)
    (same : world g s f = W) : ∀ st c last target wait current stopped, ∀ xs, Stack st xs →
      (stopped = true → current = .Known i) →
      (stopped = false → ∀ b, current = .Known b → ∀ c, Goes g W (Known f) b xs c → R c) →
      Returns (fun p => ∀ c, p.2.2.2 = .Known c → c = i ∨ R c)
        (opens.Facts.direct_row_loop3 st f g s i c last target wait current stopped) := by
  apply opens.Facts.direct_row_loop3.fixpoint_induct f g s i (motive := fun loop =>
    ∀ st c last target wait current stopped, ∀ xs, Stack st xs →
      (stopped = true → current = .Known i) →
      (stopped = false → ∀ b, current = .Known b → ∀ c, Goes g W (Known f) b xs c → R c) →
      Returns (fun p => ∀ c, p.2.2.2 = .Known c → c = i ∨ R c)
        (loop st c last target wait current stopped))
  · frame_admissible
  follows good same

private theorem popped1 {R : graph.Instance → Prop} (good : Aligned s.properties)
    (same : world g s f = W) : ∀ st c last target wait current stopped, ∀ xs, Stack st xs →
      (stopped = true → current = .Known i) →
      (stopped = false → ∀ b, current = .Known b → ∀ c, Goes g W (Known f) b xs c → R c) →
      Returns (fun p => ∀ c, p.2.2.2 = .Known c → c = i ∨ R c)
        (opens.Facts.direct_row_loop1 st f.prelude.owner f.prelude.math f.prelude.directive
          f.prelude.string f.prelude.algorithm f.prelude.invoke f.prelude.arguments f.summaries
          f.references f.settled f.candidates f.absent f.branch_names f.recovered f.offered f.offers
          f.spreads g s i c last target wait current stopped) := by
  apply opens.Facts.direct_row_loop1.fixpoint_induct f.prelude.owner f.prelude.math
    f.prelude.directive f.prelude.string f.prelude.algorithm f.prelude.invoke f.prelude.arguments
    f.summaries f.references f.settled f.candidates f.absent f.branch_names f.recovered f.offered
    f.offers f.spreads g s i (motive := fun loop =>
    ∀ st c last target wait current stopped, ∀ xs, Stack st xs →
      (stopped = true → current = .Known i) →
      (stopped = false → ∀ b, current = .Known b → ∀ c, Goes g W (Known f) b xs c → R c) →
      Returns (fun p => ∀ c, p.2.2.2 = .Known c → c = i ∨ R c)
        (loop st c last target wait current stopped))
  · frame_admissible
  follows good same

private theorem captured_self {w : graph.Name} {v b}
    (run : opens.Facts.captured f s i w c = .ok (v,d)) (eq : v = .Known b) : b = i := by
  unfold opens.Facts.captured at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    cases eq
    rfl
  · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run <;> cases Result.ok_injective run <;> cases eq

/-- The row of a reference names the reference itself or a body which it reaches. -/
theorem row_sound (good : Aligned s.properties) (same : world g s f = W)
    (plain : ∀ e, g.nodes.val[row.val]? = some e → ∀ o l r, e.term ≠ .Grace o l r) {v}
    (run : opens.Facts.direct_row f g s i row c = .ok (v,x,d)) :
    ∀ b, v = .Known b → b = i ∨ Reach g W true false (Known f) i row b := by
  unfold opens.Facts.direct_row at run
  obtain ⟨h,top,run⟩ := returned run
  obtain ⟨e,node,run⟩ := returned run
  have read := (Admit.expr_iff g h e).mp node
  have head : queries.head_loop g true row = .ok h := by
    unfold queries.path_head queries.head at top
    obtain ⟨r,same,top⟩ := returned top
    simp only [↓reduceIte] at same
    unfold «structure».plain at same
    rw [«structure».plain_loop.eq_def] at same
    obtain ⟨e',node',same⟩ := returned same
    have none := plain e' ((Admit.expr_iff g row e').mp node')
    split at same
    case h_8 o l r term => exact (none o l r term).elim
    all_goals
      cases Result.ok_injective same
      exact top
  have whole : Ends g W (Known f) i row row [] := by
    rintro b e c path next rfl
    exact ⟨b,path,next⟩
  split at run
  case h_5 w term =>
    obtain ⟨o,select,run⟩ := returned run
    cases o with
    | none =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · cases Result.ok_injective run
        simp
      · obtain ⟨⟨_,_⟩,own,run⟩ := returned run
        cases Result.ok_injective run
        exact fun b eq => .inl (captured_self own eq)
    | some q =>
      cases q with
      | Parameter _ _ =>
        cases Result.ok_injective run
        rintro b ⟨⟩
        exact .inl rfl
      | Property o m =>
        dsimp only at run
        split at run
        · cases Result.ok_injective run
          simp
        next other =>
        obtain ⟨p,member,run⟩ := returned run
        obtain ⟨st,new,run⟩ := returned run
        obtain ⟨st1,push,run⟩ := returned run
        obtain ⟨a,sum,run⟩ := returned run
        obtain ⟨⟨v1,c1⟩,see,run⟩ := returned run
        obtain ⟨⟨c2,target,wait,v2⟩,walk,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        cases Result.ok_injective run
        cases observed_value see
        obtain ⟨st',start,stack⟩ := RustM4.Stack.fresh graph.Name
        cases Result.ok_injective (start.symm.trans new)
        obtain ⟨ys,stack,ends⟩ := headed_loop0 row _ _ _ _ stack whole head _ push
        refine popped1 good same _ _ _ _ _ _ _ _ stack (by simp) ?_ _ walk
        intro _ b eq c rest
        refine ends p.body b c (.head read term ?_ ((Admit.property_iff g m p).mp member))
          ⟨a,summary_iff.mp sum,eq⟩ rest
        rw [← same]
        exact ⟨other,o,found_iff.mp select⟩
  case h_9 block term =>
    obtain ⟨st,new,run⟩ := returned run
    obtain ⟨st1,push,run⟩ := returned run
    obtain ⟨a,sum,run⟩ := returned run
    obtain ⟨⟨v1,c1⟩,see,run⟩ := returned run
    obtain ⟨⟨c2,target,wait,v2⟩,walk,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    cases Result.ok_injective run
    cases observed_value see
    obtain ⟨st',start,stack⟩ := RustM4.Stack.fresh graph.Name
    cases Result.ok_injective (start.symm.trans new)
    obtain ⟨ys,stack,ends⟩ := headed_loop2 row _ _ _ _ stack whole head _ push
    refine popped3 good same _ _ _ _ _ _ _ _ stack (by simp) ?_ _ walk
    intro _ b eq c rest
    exact ends block b c (.block read term) ⟨a,summary_iff.mp sum,eq⟩ rest
  all_goals
    cases Result.ok_injective run
    rintro b ⟨⟩
    exact .inl rfl

end RustM4.Configured.SourceAnswering
