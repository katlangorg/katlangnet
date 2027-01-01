import Proofs.M4.SourceCopyExtent
import Proofs.M4.ListedMembers
import Proofs.M4.Publish
import Proofs.M4.RootReturns
import Proofs.M4.Builder

/-! What one copy of clause text leaves alone. No step writes a spelling,
a pattern, a parent level or the next identity: a copied body takes the
written identity that its source already has. Member lists do grow, one
new member at a time, and that member also joins the table of the graph.
So a list that was no longer than the table stays that way, even when one
copy gains several properties for a single module. This holds for every
return, whatever the graph, the kept text and the roots are. -/

namespace RustM4.Configured.SourceCopyMargin

open Aeneas.Std katlang_kernel materialization.copy Access.Root
open SourceImage.PropertyOwners (slotOf)

/-- The tables that a copy never writes, and the bound on member lists. -/
structure Steady (g h : graph.Graph) : Prop where
  names : h.names = g.names
  patterns : h.patterns = g.patterns
  levels : h.levels = g.levels
  identity : h.next_identity = g.next_identity
  counted : Lowering.Counted g → Lowering.Counted h

variable {g h k : graph.Graph} {c d : Copies}

theorem Steady.refl (g : graph.Graph) : Steady g g := ⟨rfl,rfl,rfl,rfl,id⟩

theorem Steady.trans (one : Steady g h) (two : Steady h k) : Steady g k :=
  ⟨two.names.trans one.names,two.patterns.trans one.patterns,two.levels.trans one.levels,
    two.identity.trans one.identity,two.counted ∘ one.counted⟩

/-- An edit that keeps the members of the body keeps every bound. -/
private theorem edited {i a back} (call : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (same : x.properties = a.properties) : Steady g (back x) := by
  obtain ⟨read,rfl⟩ := slotOf call
  refine ⟨rfl,rfl,rfl,rfl,fun count j b get => ?_⟩
  by_cases eq : j = i
  · subst j
    cases Option.some.inj (get.symm.trans (Lowering.put_self read x))
    rw [same]
    exact count i a read
  rw [Lowering.put_other _ eq] at get
  exact count j b get

/-- The table and one list grow together, by the same member. -/
private theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Steady g h := by
  have whole := call
  unfold graph.Graph.declare at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨read,rfl⟩ := slotOf edit
  change g.bodies.val[p.owner.val]? = some a at read
  refine ⟨rfl,rfl,rfl,rfl,fun count => ?_⟩
  have room : g.members.val.length < Usize.max := by
    have bound := v.property
    rw [Host.pushedAny push,List.length_append,List.length_singleton] at bound
    omega
  obtain ⟨_,_,run,step⟩ := Lowering.declare (g := g) (p := p) read room ((count _ _ read).trans_lt room)
  cases Result.ok_injective (run.symm.trans whole)
  exact (step.preserves read count).2.2

/-- A fresh copy starts without members. -/
private theorem again {i j} (call : graph.Graph.again g i = .ok (j,h)) : Steady g h := by
  unfold graph.Graph.again at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨rfl,rfl,rfl,rfl,fun count l b get => ?_⟩
  change v.val[l.val]? = some b at get
  rw [Host.pushedAny push] at get
  by_cases inside : l.val < g.bodies.val.length
  · rw [List.getElem?_append_left inside] at get
    exact count l b get
  rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at get
  cases List.mem_singleton.mp (List.mem_of_getElem? get)
  exact Nat.zero_le _

private theorem bundled {rows out} (call : c.bundle g rows = .ok (out,h)) : Steady g h := by
  unfold Copies.bundle at call
  split at call
  · cases Result.ok_injective call; exact .refl _
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl,rfl,id⟩

private theorem chained {tail out} (call : c.chain g tail = .ok (out,h)) : Steady g h := by
  unfold Copies.chain at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl,rfl,id⟩
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl,rfl,rfl,id⟩

private theorem termed {t out} (call : c.term g t = .ok (out,h)) : Steady g h := by
  unfold Copies.term at call
  cases t <;> dsimp only at call
  case Capture | List =>
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    cases Result.ok_injective call
    exact bundled rows
  case Call | Select =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    cases Result.ok_injective call
    exact bundled rows
  case Dot arguments _ =>
    obtain ⟨⟨_,_⟩,passed,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    cases arguments with
    | none => cases Result.ok_injective passed; exact .refl _
    | some =>
      obtain ⟨⟨_,_⟩,rows,passed⟩ := returned passed
      cases Result.ok_injective passed
      exact bundled rows
  case Comparison =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,links,call⟩ := returned call
    cases Result.ok_injective call
    exact chained links
  case Grace | Block | Spread | Unary =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact .refl _
  case Binary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact .refl _
  all_goals cases Result.ok_injective call; exact .refl _

private theorem reached {i} (call : c.reach g i = .ok (d,h)) : Steady g h := by
  unfold Copies.reach at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call; exact .refl _
  obtain ⟨⟨_,_⟩,body,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact again body

private theorem inner {i} (call : c.inner g i = .ok (d,h)) : Steady g h := by
  unfold Copies.inner at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact reached call
  cases Result.ok_injective call
  exact .refl _

private theorem nested : ∀ it c g,
    Returns (fun out => Steady g out.2) (Copies.enter_loop it c g) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it c g, Returns (fun out => Steady g out.2) (loop it c g))
  · frame_admissible
  intro loop ih it c g out run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl _
  | some =>
    obtain ⟨⟨_,_⟩,first,run⟩ := returned run
    exact (inner first).trans (ih _ _ _ _ run)

private theorem entered {text i} (call : c.enter g text i = .ok (d,h)) : Steady g h := by
  unfold Copies.enter at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact nested _ _ _ _ call

private theorem visited {n} (call : c.visit g n = .ok (d,h)) : Steady g h := by
  unfold Copies.visit at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call; exact .refl _
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨t,_,_⟩,_,call⟩ := returned call
  cases t <;> dsimp only at call
  case Block => exact inner call
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact .refl _

private theorem exited {n} (call : c.leave g n = .ok (d,h)) : Steady g h := by
  unfold Copies.leave at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,term,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact (termed term).trans ⟨rfl,rfl,rfl,rfl,id⟩

private theorem members (c : Copies) (copy : graph.Instance) : ∀ it g,
    Returns (fun out => Steady g out) (c.declarations_loop it g copy) := by
  apply Copies.declarations_loop.fixpoint_induct c copy
    (motive := fun loop => ∀ it g, Returns (fun out => Steady g out) (loop it g))
  · frame_admissible
  intro loop ih it g out run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl _
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,first,run⟩ := returned run
    exact (declared first).trans (ih _ _ _ run)

/-- The last edit replaces the written fields and keeps the members. -/
private theorem closed {text i} (call : c.close g text i = .ok (d,h)) : Steady g h := by
  unfold Copies.close at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,opens,call⟩ := returned call
  obtain ⟨⟨_,_⟩,output,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,added,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  unfold Copies.declarations at added
  obtain ⟨_,_,added⟩ := returned added
  obtain ⟨_,_,added⟩ := returned added
  obtain ⟨_,_,added⟩ := returned added
  exact (bundled opens).trans ((bundled output).trans
    ((members _ _ _ _ _ added).trans (edited edit _ rfl)))

private theorem seeded : ∀ it g c,
    Returns (fun out => Steady g out.1) (Copies.of_loop0 it g c) := by
  apply Copies.of_loop0.fixpoint_induct
    (motive := fun loop => ∀ it g c, Returns (fun out => Steady g out.1) (loop it g c))
  · frame_admissible
  intro loop ih it g c out run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl _
  | some =>
    obtain ⟨⟨_,_⟩,first,run⟩ := returned run
    exact (reached first).trans (ih _ _ _ _ run)

private theorem drained (text : Slice materialization.Original) : ∀ g c,
    Returns (fun out => Steady g out.1) (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text
    (motive := fun loop => ∀ g c, Returns (fun out => Steady g out.1) (loop g c))
  · frame_admissible
  intro loop ih g c out run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl _
  | some task =>
    cases task <;> obtain ⟨⟨_,_⟩,first,run⟩ := returned run
    · exact (entered first).trans (ih _ _ _ run)
    · exact (closed first).trans (ih _ _ _ run)
    · exact (visited first).trans (ih _ _ _ run)
    · exact (exited first).trans (ih _ _ _ run)

/-- Every return of a copy, for any list of roots. -/
theorem source_copy_steady {text roots} (call : Copies.of g text roots = .ok (c,h)) :
    Steady g h := by
  unfold Copies.of at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,rest,call⟩ := returned call
  cases Result.ok_injective call
  exact (seeded _ _ _ _ first).trans (drained _ _ _ _ rest)

/-- Each prefix after the initial root iterator preserves exactly the
same four tables and the declaration bound as the completed copy. -/
theorem source_copy_prefix_steady {text roots v}
    (walk : SourceCopyExtent.Prefix g text roots h c v) : Steady g h := by
  induction walk with
  | start _ run => exact seeded _ _ _ _ run
  | enter _ _ run ih => exact ih.trans (entered run)
  | close _ _ run ih => exact ih.trans (closed run)
  | visit _ _ run ih => exact ih.trans (visited run)
  | leave _ _ run ih => exact ih.trans (exited run)

end RustM4.Configured.SourceCopyMargin
