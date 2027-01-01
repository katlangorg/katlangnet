import Proofs.M4.SourceEnteringClosed

/-! What stays true of a copied expression and of a closed body while the copier goes on,
and the order of its stack: whatever a task still needs was copied, or lies above it. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel Clauses Clauses.CopyWalk materialization.copy
open Host.Storage (TermAddress)

/-- The tables and the index only grew. -/
structure Onward (g : graph.Graph) (c : Copies) (h : graph.Graph) (d : Copies) : Prop where
  nodes : g.nodes.val <+: h.nodes.val
  rows : g.rows.val <+: h.rows.val
  links : g.links.val <+: h.links.val
  members : g.members.val <+: h.members.val
  bodies : g.bodies.val.length ≤ h.bodies.val.length
  words : h.names = g.names
  placed : ∀ n m, Placed c n m → Placed d n m
  housed : ∀ i j, Housed c i j → Housed d i j

variable {a g h : graph.Graph} {c d : Copies} {text : Slice materialization.Original}

/-- The children of a term stay while the two tables of lists only grow. -/
theorem children_later {t : graph.Term} {es : List Ownership.Address}
    (rows : g.rows.val <+: h.rows.val) (links : g.links.val <+: h.links.val)
    (read : Ownership.children g t = some es) : Ownership.children h t = some es := by
  cases t
  case Capture | List | Call | Select =>
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,at_old rows get,rfl⟩
  case Dot _ _ _ args _ =>
    cases args
    · exact read
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,at_old rows get,rfl⟩
  case Comparison =>
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,at_old links get,rfl⟩
  all_goals exact read

theorem Onward.children {t : graph.Term} {es : List Ownership.Address}
    (keep : Onward g c h d) (read : Ownership.children g t = some es) :
    Ownership.children h t = some es := children_later keep.rows keep.links read

theorem Onward.reads {t : graph.Term} (keep : Onward g c h d) (valid : Handled g t) : Handled h t := by
  have nodes := keep.nodes.length_le
  have rows := keep.rows.length_le
  have links := keep.links.length_le
  have bodies := keep.bodies
  have words := keep.words
  refine valid.imp_left fun entry => ?_
  cases entry with
  | grace inside => exact .grace (inside.trans_le nodes)
  | hole => exact .hole
  | ordinary inside =>
    refine .ordinary ?_
    cases t with
    | Number | Boolean | Empty => trivial
    | Hole | Grace => exact inside.elim
    | Text | Read | Parameter =>
      change _ < h.names.words.val.length
      rw [words]
      exact inside
    | Block => exact Nat.lt_of_lt_of_le inside bodies
    | List | Capture => exact Nat.lt_of_lt_of_le inside rows
    | Call | Select => exact ⟨inside.1.trans_le nodes,inside.2.trans_le rows⟩
    | Unary | Spread => exact Nat.lt_of_lt_of_le inside nodes
    | Binary => exact ⟨inside.1.trans_le nodes,inside.2.trans_le nodes⟩
    | Comparison => exact ⟨inside.1.trans_le nodes,inside.2.trans_le links⟩
    | Dot =>
      refine ⟨inside.1.trans_le nodes,?_,inside.2.2.1.trans_le nodes,
        fun r mem => (inside.2.2.2 r mem).trans_le rows⟩
      rw [words]
      exact inside.2.1

/-- A body moves to its copy. A module stays where it is. -/
def Settles (a : graph.Graph) (c : Copies) (i j : graph.Instance) : Prop :=
  Housed c i j ∨ j = i ∧ ∀ x, a.bodies.val[i.val]? = some x → x.module ≠ none

theorem Settles.later {i j} (keep : ∀ i j, Housed c i j → Housed d i j) (hit : Settles a c i j) :
    Settles a d i j := hit.imp_left (keep i j)

/-- An expression next to its copy. -/
def Expressed (a g : graph.Graph) (c : Copies) (n m : graph.Node) : Prop :=
  ∃ e f es fs, a.nodes.val[n.val]? = some e ∧ g.nodes.val[m.val]? = some f ∧
    Ownership.children a e.term = some es ∧ Ownership.children g f.term = some fs ∧
    List.Forall₂ (Moves c) es fs ∧
    (∀ i, e.term = .Block i → ∃ j, f.term = .Block j ∧ Settles a c i j) ∧
    ((∀ i, e.term ≠ .Block i) → ∀ i, f.term ≠ .Block i)

theorem Expressed.later {n m} (keep : Onward g c h d) (old : Expressed a g c n m) :
    Expressed a h d n m := by
  obtain ⟨e,f,es,fs,source,place,kids,more,each,block,plain⟩ := old
  refine ⟨e,f,es,fs,source,at_old keep.nodes place,kids,keep.children more,
    each.imp fun _ _ hit => ⟨keep.placed _ _ hit.1,hit.2⟩,fun i term => ?_,plain⟩
  obtain ⟨j,eq,hit⟩ := block i term
  exact ⟨j,eq,hit.later keep.housed⟩

/-- A list of expressions next to its copy. -/
def RowCopy (a g : graph.Graph) (c : Copies) (r s : graph.Rows) : Prop :=
  ∃ us vs, a.rows.val[r.val]? = some us ∧ g.rows.val[s.val]? = some vs ∧
    List.Forall₂ (Placed c) us.val vs.val

theorem RowCopy.later {r s} (keep : Onward g c h d) (old : RowCopy a g c r s) :
    RowCopy a h d r s := by
  obtain ⟨us,vs,source,place,each⟩ := old
  exact ⟨us,vs,source,at_old keep.rows place,each.imp keep.placed⟩

/-- A closed body next to its source. -/
structure Finished (a : graph.Graph) (text : Slice materialization.Original) (g : graph.Graph)
    (c : Copies) (i j : graph.Instance) (x : graph.Algorithm) (o : materialization.Original)
    (y : graph.Algorithm) : Prop where
  source : a.bodies.val[i.val]? = some x
  saved : text.val[i.val]? = some o
  place : g.bodies.val[j.val]? = some y
  kind : y.kind = o.kind
  parameters : y.parameters = o.parameters
  parent : y.parent = x.parent
  opens : RowCopy a g c o.opens y.opens
  output : RowCopy a g c o.output y.output
  arms : List.Forall₂ (fun p q : graph.Arm => q.patterns = p.patterns ∧
    Settles a c p.body q.body) x.arms.val y.arms.val
  properties : List.Forall₂ (fun m k : graph.Member => ∃ p q, a.members.val[m.val]? = some p ∧
    g.members.val[k.val]? = some q ∧ q.owner = j ∧ Settles a c p.body q.body)
      x.properties.val y.properties.val

theorem Finished.later {i j x o y} (keep : Onward g c h d)
    (same : h.bodies.val[j.val]? = g.bodies.val[j.val]?) (old : Finished a text g c i j x o y) :
    Finished a text h d i j x o y := by
  refine ⟨old.source,old.saved,same.trans old.place,old.kind,old.parameters,old.parent,
    old.opens.later keep,old.output.later keep,
    old.arms.imp fun _ _ hit => ⟨hit.1,hit.2.later keep.housed⟩,old.properties.imp ?_⟩
  rintro m k ⟨p,q,source,place,owner,hit⟩
  exact ⟨p,q,source,at_old keep.members place,owner,hit.later keep.housed⟩

/-- The body whose contents a task writes. -/
def holder : Step → Option graph.Instance
  | .Body i | .Close i => some i
  | _ => none

/-- The bodies that are still to be closed. -/
def waiting (xs : List Step) : List graph.Instance := xs.filterMap holder

/-- The expressions whose copy is still to be written. -/
def leaves (xs : List Step) : Nat := (xs.map fun | .Leave _ => 1 | _ => 0).sum

theorem waiting_append (xs ys : List Step) : waiting (xs ++ ys) = waiting xs ++ waiting ys :=
  List.filterMap_append

theorem waiting_bodies (js : List graph.Instance) :
    waiting (js.map materialization.copy.Task.Body) = js := by
  induction js with
  | nil => rfl
  | cons j js ih => exact congrArg (j :: ·) ih

theorem waiting_visits (ns : List graph.Node) :
    waiting (ns.map materialization.copy.Task.Visit) = [] := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact ih

theorem leaves_append (xs ys : List Step) : leaves (xs ++ ys) = leaves xs + leaves ys := by
  simp [leaves]

theorem leaves_bodies (js : List graph.Instance) :
    leaves (js.map materialization.copy.Task.Body) = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih => simpa [leaves] using ih

theorem leaves_visits (ns : List graph.Node) :
    leaves (ns.map materialization.copy.Task.Visit) = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simpa [leaves] using ih

/-- What a task needs when its turn comes. -/
def Owed (a : graph.Graph) (text : Slice materialization.Original) (c : Copies)
    (soon : graph.Node → Prop) : Step → Prop
  | .Leave n => ∀ e es, a.nodes.val[n.val]? = some e → Ownership.children a e.term = some es →
      (∀ y ∈ es, soon y.1) ∧ ∀ i x, e.term = .Block i → a.bodies.val[i.val]? = some x →
        x.module = none → ∃ j, Housed c i j
  | .Close i => ∀ x o us vs, a.bodies.val[i.val]? = some x → text.val[i.val]? = some o →
      a.rows.val[o.opens.val]? = some us → a.rows.val[o.output.val]? = some vs →
      (∀ n ∈ us.val ++ vs.val, soon n) ∧ ∀ k ∈ nested_bodies a x, ∀ z,
        a.bodies.val[k.val]? = some z → z.module = none → ∃ j, Housed c k j
  | _ => True

/-- Each task of a stack finds what it needs, copied before or by the tasks above it. -/
def Backed (a : graph.Graph) (text : Slice materialization.Original) (c : Copies) :
    (graph.Node → Prop) → List Step → Prop
  | _, [] => True
  | soon, x :: xs => Owed a text c soon x ∧
      Backed a text c (fun n => soon n ∨ x = .Visit n ∨ x = .Leave n) xs

theorem Owed.later {soon near : graph.Node → Prop} {x : Step} (more : ∀ n, soon n → near n)
    (keep : ∀ i j, Housed c i j → Housed d i j) (old : Owed a text c soon x) :
    Owed a text d near x := by
  cases x with
  | Body | Visit => trivial
  | Leave n =>
    intro e es read kids
    obtain ⟨one,two⟩ := old e es read kids
    exact ⟨fun y mem => more _ (one y mem),fun i x term get own =>
      (two i x term get own).imp fun _ => keep _ _⟩
  | Close i =>
    intro x o us vs read saved opens output
    obtain ⟨one,two⟩ := old x o us vs read saved opens output
    exact ⟨fun y mem => more _ (one y mem),fun k mem z get own =>
      (two k mem z get own).imp fun _ => keep _ _⟩

theorem Backed.later {soon near : graph.Node → Prop} {xs : List Step}
    (more : ∀ n, soon n → near n) (keep : ∀ i j, Housed c i j → Housed d i j)
    (old : Backed a text c soon xs) : Backed a text d near xs := by
  induction xs generalizing soon near with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨old.1.later more keep,ih (fun n hit => hit.imp_left (more n)) old.2⟩

theorem Backed.queue {soon : graph.Node → Prop} {ys xs : List Step}
    (free : ∀ y ∈ ys, (∃ n, y = .Visit n) ∨ ∃ i, y = .Body i)
    (rest : Backed a text c (fun n => soon n ∨ .Visit n ∈ ys) xs) :
    Backed a text c soon (ys ++ xs) := by
  induction ys generalizing soon with
  | nil => exact rest.later (fun n hit => hit.elim id (by simp)) fun _ _ => id
  | cons y ys ih =>
    refine ⟨?_,ih (fun z mem => free z (List.mem_cons_of_mem _ mem)) (rest.later ?_ fun _ _ => id)⟩
    · rcases free y List.mem_cons_self with ⟨n,rfl⟩ | ⟨i,rfl⟩ <;> trivial
    intro n hit
    rcases hit with old | mem
    · exact .inl (.inl old)
    rcases List.mem_cons.mp mem with eq | mem
    · exact .inl (.inr (.inl eq.symm))
    exact .inr mem

end RustM4.Configured.SourceEntering
