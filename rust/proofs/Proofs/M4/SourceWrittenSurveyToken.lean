import Proofs.M4.SourceWrittenSurveyLine
import Proofs.M4.SourceLocatingCopies

/-! A written origin identifies a visit. A synthetic receiver spread is
immediately followed by the replacement call of the same dot. This gives
the spread a separate, stable key even after more nodes are appended. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership Roles
open SourceSettling (Grows)
open SourceLocating (Origins)

inductive Ticket (m : overlay.Map) (z : graph.Node) : Key → Prop
  | source {p n} : m.places.val[z.val]? = some p → p.origin = .Written n → Ticket m z (n,false)
  | inserted {p q n} : m.places.val[z.val]? = some p → (∀ y, p.origin ≠ .Written y) →
      m.places.val[z.val+1]? = some q → q.origin = .Written n → Ticket m z (n,true)

variable {m u : overlay.Map} {z : graph.Node} {k l : Key}

theorem Ticket.unique (a : Ticket m z k) (b : Ticket m z l) : k = l := by
  cases a with
  | source hit eq =>
    cases b with
    | source hit' eq' =>
      cases Option.some.inj (hit.symm.trans hit')
      cases eq.symm.trans eq'
      rfl
    | inserted hit' no =>
      cases Option.some.inj (hit.symm.trans hit')
      exact (no _ eq).elim
  | inserted hit no next eq =>
    cases b with
    | source hit' eq' =>
      cases Option.some.inj (hit.symm.trans hit')
      exact (no _ eq').elim
    | inserted hit' _ next' eq' =>
      cases Option.some.inj (next.symm.trans next')
      cases eq.symm.trans eq'
      rfl

theorem Ticket.later (a : Ticket m z k) (keep : Origins m u) : Ticket u z k := by
  cases a with
  | source hit eq =>
    obtain ⟨_,now,same⟩ := keep _ _ hit
    exact .source now (same.trans eq)
  | inserted hit no next eq =>
    obtain ⟨_,now,same⟩ := keep _ _ hit
    obtain ⟨_,last,origin⟩ := keep _ _ next
    exact .inserted now (fun y e => no y (same.symm.trans e)) last (origin.trans eq)

structure Context where
  graph : graph.Graph
  map : overlay.Map
  refs : Roles.References
  inputs : Inputs
  aside : Nat → Prop
  key : Key

namespace Context

variable {c : Context} {xs ys : List Roles.Read} {i j : Nat} {s t : Roles.Jobs}

structure Spent (c : Context) (i : Nat) (xs : List Roles.Read) : Prop where
  tags : ∀ p ∈ xs, ∃ l, Ticket c.map p.1 l ∧ (c.aside l.1.val → p.2 = .Callable)
  bound : ∀ n, Ticket c.map n c.key → ¬c.aside c.key.1.val → (xs.map Prod.fst).count n ≤ i

private theorem Spent.zero (c : Context) : Spent c 0 [] := ⟨nofun,by simp⟩

private theorem Spent.join (a : Spent c i xs) (b : Spent c j ys) : Spent c (i+j) (xs ++ ys) := by
  refine ⟨fun p hit => (List.mem_append.mp hit).elim (a.tags p) (b.tags p),fun n tag free => ?_⟩
  rw [List.map_append,List.count_append]
  exact Nat.add_le_add (a.bound n tag free) (b.bound n tag free)

def Covers (c : Context) (s : Roles.Jobs) (i : Nat) : Prop :=
  ∀ ⦃ts xs⦄, Path c.graph c.refs c.inputs (s ++ ts) xs →
    ∃ ys zs, xs = ys ++ zs ∧ Spent c i ys ∧ Path c.graph c.refs c.inputs ts zs

private theorem Covers.done (c : Context) : Covers c [] 0 :=
  fun {_ _} h => ⟨[],_,rfl,.zero c,h⟩

private theorem Covers.add (a : Covers c s i) (b : Covers c t j) : Covers c (s ++ t) (i+j) := by
  intro ts xs path
  rw [List.append_assoc] at path
  obtain ⟨u,_,rfl,first,tail⟩ := a path
  obtain ⟨v,w,rfl,more,last⟩ := b tail
  exact ⟨u ++ v,w,(List.append_assoc ..).symm,first.join more,last⟩

def Visit (c : Context) (n : graph.Node) (force : Prop) (i : Nat) : Prop :=
  ∀ a : signature.Role, (force → a = .Callable) → Covers c [.Visit n a] i

theorem Visit.weaken {a d} (h : Visit c z a i) (more : a → d) (le : i ≤ j) :
    Visit c z d j := by
  intro role ok ts xs path
  obtain ⟨_,_,eq,xs,tail⟩ := h role (ok ∘ more) path
  exact ⟨_,_,eq,⟨xs.tags,fun n tag free => (xs.bound n tag free).trans le⟩,tail⟩

def Must (a : Prop) (x : Address) : Prop :=
  x.2 = .inr .Callee ∨ x.2 = .inr .Fallback ∨ x.2 = .inr .Grace ∧ a

def Parts (c : Context) (a : Prop) (es : List Address) (ws : List Nat) : Prop :=
  List.Forall₂ (fun e w => Visit c e.1 (Must a e) w) es ws

variable {a : Prop} {ws : List Nat} {es : List Address} {v : alloc.vec.Vec graph.Node}
  {r : graph.Rows} {e : graph.Expression}

private theorem childJobs {idx : Usize} (read : c.graph.nodes.val[z.val]? = some e)
    (edges : children c.graph e.term = some es)
    (all : List.Forall₂ (fun (x : Address) w => Visit c x.1 False w) (es.drop idx.val) ws) :
    Covers c [.Children z idx] ws.sum := by
  induction ws generalizing idx with
  | nil =>
    intro ts xs walk
    cases walk with
    | lastChild _ _ _ tail => exact ⟨[],_,rfl,.zero c,tail⟩
    | child here list hit =>
      cases Option.some.inj (read.symm.trans here)
      cases Option.some.inj (edges.symm.trans list)
      have := all.length_eq
      simp only [List.length_drop,List.length_nil] at this
      have := (List.getElem?_eq_some_iff.mp hit).choose
      omega
  | cons w ws ih =>
    intro ts xs walk
    cases walk with
    | lastChild here list hit =>
      cases Option.some.inj (read.symm.trans here)
      cases Option.some.inj (edges.symm.trans list)
      have := all.length_eq
      have := List.getElem?_eq_none_iff.mp hit
      simp_all
    | @child j _ _ _ _ _ x _ here list hit step _ tail =>
      cases Option.some.inj (read.symm.trans here)
      cases Option.some.inj (edges.symm.trans list)
      obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp hit
      rw [List.drop_eq_getElem_cons low,eq,← step] at all
      cases all with
      | cons first more => exact ((first .Value nofun).add (ih (idx := j) more)) tail

private theorem slotJobs {idx : Usize} (read : c.graph.rows.val[r.val]? = some v)
    (all : List.Forall₂ (fun n w => Visit c n False w) (v.val.drop idx.val) ws)
    (arg : signature.roles.Argument) : Covers c [.Slot r idx arg] ws.sum := by
  induction ws generalizing idx arg with
  | nil =>
    intro ts xs walk
    cases walk with
    | lastArg _ _ tail => exact ⟨[],_,rfl,.zero c,tail⟩
    | arg here hit =>
      cases Option.some.inj (read.symm.trans here)
      have := all.length_eq
      simp only [List.length_drop,List.length_nil] at this
      have := (List.getElem?_eq_some_iff.mp hit).choose
      omega
  | cons w ws ih =>
    intro ts xs walk
    cases walk with
    | lastArg here hit =>
      cases Option.some.inj (read.symm.trans here)
      have := all.length_eq
      have := List.getElem?_eq_none_iff.mp hit
      simp_all
    | @arg j k _ _ _ _ _ _ x expr here hit step _ _ _ _ tail =>
      cases Option.some.inj (read.symm.trans here)
      obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp hit
      rw [List.drop_eq_getElem_cons low,eq,← step] at all
      cases all with
      | cons first more =>
        exact ((first _ nofun).add (ih (idx := j) more (nextSlot c.graph c.refs c.inputs arg x expr.term k))) tail

private theorem ordinary (parts : Parts c a es ws)
    (plain : ∀ x ∈ es, ¬Must a x) :
    List.Forall₂ (fun (x : Address) w => Visit c x.1 False w) es ws := by
  induction parts with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (Visit.weaken h (plain _ List.mem_cons_self) le_rfl)
      (ih fun _ mem => plain _ (List.mem_cons_of_mem _ mem))

private theorem slots (read : c.graph.rows.val[r.val]? = some v)
    (parts : Parts c a (arguments v.val) ws) (arg) :
    Covers c [.Slot r 0#usize arg] ws.sum := by
  apply slotJobs read _ arg
  change List.Forall₂ _ (v.val.drop 0) _
  rw [List.drop_zero,← SourceChoosing.arguments_fst v.val]
  exact List.forall₂_map_left_iff.mpr (ordinary parts (by simp [Must,arguments]))

private theorem spawned (read : c.graph.nodes.val[z.val]? = some e)
    (edges : children c.graph e.term = some es) (parts : Parts c a es ws)
    (role : signature.Role) (ok : a → role = .Callable) :
    Covers c (spawn c.graph c.refs c.inputs z role e.term) ws.sum := by
  have simple (plain : ∀ x ∈ es, ¬Must a x) : Covers c [.Children z 0#usize] ws.sum :=
    childJobs read edges (by change List.Forall₂ _ (es.drop 0) _; rw [List.drop_zero]; exact ordinary parts plain)
  cases eq : e.term <;> rw [eq] at edges <;> simp only [spawn]
  case Call x r =>
    obtain ⟨v,at_,rfl⟩ := Option.map_eq_some_iff.mp edges
    cases parts with
    | cons h rest => exact (h .Callable fun _ => rfl).add (slots at_ rest _)
  case Dot x word loc rows fall =>
    cases rows with
    | none =>
      cases Option.some.inj edges
      cases parts with
      | cons h rest =>
        cases rest with
        | cons f rest =>
          cases rest
          exact (h _ (by simp [Must,tagged])).add (f .Callable fun _ => rfl)
    | some r =>
      obtain ⟨v,at_,rfl⟩ := Option.map_eq_some_iff.mp edges
      cases parts with
      | cons h rest =>
        cases rest with
        | cons f more =>
          exact (h _ (by simp [Must,tagged])).add
            ((f .Callable fun _ => rfl).add (slots at_ more _))
  case Grace =>
    cases Option.some.inj edges
    cases parts with
    | cons h rest =>
      cases rest
      rw [List.sum_singleton]
      exact h role (by simpa [Must,tagged] using ok)
  case Capture | List | Select | Comparison =>
    apply simple
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp edges
    simp [Must,tagged]
  case Spread | Binary | Unary =>
    apply simple
    cases Option.some.inj edges
    simp [Must,tagged]
  all_goals
    cases Option.some.inj edges
    cases parts
    exact .done c

theorem node {l : Key} (read : c.graph.nodes.val[z.val]? = some e)
    (edges : children c.graph e.term = some es) (parts : Parts c a es ws)
    (tag : Ticket c.map z l) (aside : c.aside l.1.val → a) (le : ws.sum ≤ i)
    (room : c.key = l → ¬c.aside l.1.val → 1 + ws.sum ≤ i) :
    Visit c z a i := by
  intro role ok ts xs path
  cases path with
  | visit _ hit _ _ tail =>
    cases Option.some.inj (read.symm.trans hit)
    obtain ⟨ys,zs,rfl,spent,more⟩ := spawned read edges parts role ok tail
    refine ⟨(z,role)::ys,zs,rfl,⟨?_,?_⟩,more⟩
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ⟨l,tag,ok ∘ aside⟩
      exact spent.tags _ inside
    intro n here free
    have low := spent.bound n here free
    by_cases same : z = n
    · subst n
      have eq := here.unique tag
      have := room eq (eq ▸ free)
      simp only [List.map_cons,List.count_cons_self]
      omega
    simpa [same] using low.trans le

end Context
end RustM4.Configured.SourceWrittenSurvey
