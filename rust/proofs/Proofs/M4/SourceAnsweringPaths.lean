import Proofs.M4.SourceAnsweringHeads
import Proofs.M4.SourceLocatingLow
import Proofs.M4.SourceRecordingCopies
import Proofs.M4.SearchOffers
import Proofs.M4.StoredMembers
import Proofs.M4.PostedPath

/-! A written path selects bodies through the direct namespaces of the bodies
before it. The namespaces are a parameter here, so the same paths describe
the known answers of the solver, its possible later answers, and the sets of
a finished cover. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open Lookup (Shown)
open katlang_kernel.«structure»

/-- The declarations that a path reads. They stay fixed in the solver. -/
structure World where
  see : graph.Instance → graph.Name → graph.Member → Prop
  has : Bool → graph.Instance → graph.Name → graph.Member → Prop

/-- What a body offers to an `open`, in the two tables of declarations. -/
def Public (g : graph.Graph) (own other : scope.Index graph.Member) (b : graph.Instance)
    (w : graph.Name) (m : graph.Member) : Prop :=
  ∃ q p, Entry own b w q ∧ g.members.val[q.val]? = some p ∧
    ((p.public = true ∧ m = q) ∨ (p.public = false ∧ Entry other b w m))

theorem public_iff {g : graph.Graph} {s : scope.Scopes} {f : Facts} {b w m}
    (table : Aligned f.offered) :
    Public g s.properties f.offered b w m ↔ Shown g s f b w (some m) := by
  constructor
  · rintro ⟨q,p,hit,member,⟨visible,rfl⟩ | ⟨hidden,other⟩⟩
    · exact .first hit member visible
    · refine .later hit member hidden ?_
      obtain ⟨out,_,exactly⟩ := Ownership.indexed table b w
      have same := (exactly m).mpr other
      subst same
      exact exactly
  · intro h
    cases h with
    | first hit member visible => exact ⟨_,_,hit,member,.inl ⟨visible,rfl⟩⟩
    | later hit member hidden other => exact ⟨_,_,hit,member,.inr ⟨hidden,(other m).mp rfl⟩⟩

def world (g : graph.Graph) (s : scope.Scopes) (f : Facts) : World where
  see i w m := m ≠ f.prelude.directive ∧ Sees s i w m
  has pub b w m := (pub = true ∧ Public g s.properties f.offered b w m) ∨
    (pub = false ∧ Entry s.properties b w m)

/-- A body without members. -/
def World.Barren (W : World) (b : graph.Instance) : Prop := ∀ pub w m, ¬W.has pub b w m

variable {g : graph.Graph} {W : World} {loose pub : Bool}
variable {D E : graph.Instance → graph.Instance → Prop} {i : graph.Instance}

/-- The body which a path names, before its own namespace is read. -/
inductive Paths (g : graph.Graph) (W : World) (loose pub : Bool)
    (D : graph.Instance → graph.Instance → Prop) (i : graph.Instance) :
    graph.Node → graph.Instance → Prop
  | grace {n e o l r b} (skip : loose = true) (read : g.nodes.val[n.val]? = some e)
      (term : e.term = .Grace o l r) (rest : Paths g W loose pub D i o b) :
      Paths g W loose pub D i n b
  | head {n e w m p} (read : g.nodes.val[n.val]? = some e) (term : e.term = .Read w)
      (see : W.see i w m) (member : g.members.val[m.val]? = some p) :
      Paths g W loose pub D i n p.body
  | block {n e b} (read : g.nodes.val[n.val]? = some e) (term : e.term = .Block b) :
      Paths g W loose pub D i n b
  | step {n e r w k f b c m p} (read : g.nodes.val[n.val]? = some e)
      (term : e.term = .Dot r w k none f) (rest : Paths g W loose pub D i r b) (next : D b c)
      (has : W.has pub c w m) (member : g.members.val[m.val]? = some p) :
      Paths g W loose pub D i n p.body

/-- The namespace at the end of a path. -/
def Reach (g : graph.Graph) (W : World) (loose pub : Bool)
    (D : graph.Instance → graph.Instance → Prop) (i : graph.Instance) (n : graph.Node)
    (c : graph.Instance) : Prop :=
  ∃ b, Paths g W loose pub D i n b ∧ D b c

/-- More namespaces give more paths. A body without members cannot be passed. -/
private theorem Paths.mono {wide : Bool} (flag : loose = true → wide = true)
    (more : ∀ b c, D b c → E b c ∨ W.Barren c) {n b} (h : Paths g W loose pub D i n b) :
    Paths g W wide pub E i n b := by
  induction h with
  | grace skip read term _ ih => exact .grace (flag skip) read term ih
  | head read term see member => exact .head read term see member
  | block read term => exact .block read term
  | step read term _ next has member ih =>
    rcases more _ _ next with next | empty
    · exact .step read term ih next has member
    · exact absurd has (empty _ _ _)

theorem Reach.mono {wide : Bool} (flag : loose = true → wide = true)
    (more : ∀ b c, D b c → E b c ∨ W.Barren c) {n c} (h : Reach g W loose pub D i n c) :
    Reach g W wide pub E i n c ∨ W.Barren c := by
  obtain ⟨b,path,next⟩ := h
  rcases more _ _ next with next | empty
  · exact .inl ⟨b,path.mono flag more,next⟩
  · exact .inr empty

theorem Reach.more {wide : Bool} (flag : loose = true → wide = true)
    (more : ∀ b c, D b c → E b c) {n c} (h : Reach g W loose pub D i n c) :
    Reach g W wide pub E i n c := by
  obtain ⟨b,path,next⟩ := h
  exact ⟨b,path.mono flag (fun _ _ h => .inl (more _ _ h)),more _ _ next⟩

/-- The direct namespace that the solver has found. -/
def Known (f : Facts) (b c : graph.Instance) : Prop :=
  ∃ a, f.summaries.val[b.val]? = some a ∧ a.direct = .Known c

/-- A direct namespace that the solver may still find. -/
def Poss (f : Facts) (b c : graph.Instance) : Prop :=
  ∃ a, f.summaries.val[b.val]? = some a ∧ (a.direct = .Known c ∨ a.direct = .Pending)

theorem Known.poss {f : Facts} {b c} (h : Known f b c) : Poss f b c := by
  obtain ⟨a,read,eq⟩ := h
  exact ⟨a,read,.inl eq⟩

/-- An answer of a target against the bodies known now (`A`) and those possible later (`B`). -/
structure Says (A B : graph.Instance → Prop) (o : Open) : Prop where
  sound : ∀ k, o = .Provider k → A k
  last : o ≠ .Pending → ∀ k, B k → o = .Provider k
  found : ∀ k, A k → o ≠ .Pending

variable {f : Facts} {s : scope.Scopes} {n : graph.Node}

/-- The head of a target and each of its members pass through their own namespace. -/
theorem Says.namespaced {o o' : Open} {c c' : solve.Changes}
    (h : Says (Paths g W false pub (Known f) i n) (Paths g W false pub (Poss f) i n) o)
    (run : opens.Facts.open_namespace f o c = .ok (o',c')) :
    Says (Reach g W false pub (Known f) i n) (Reach g W false pub (Poss f) i n) o' := by
  unfold opens.Facts.open_namespace at run
  cases o with
  | Pending =>
    cases Result.ok_injective run
    refine ⟨by simp,by simp,?_⟩
    rintro k ⟨b,path,_⟩
    exact h.found b path
  | Invalid =>
    cases Result.ok_injective run
    refine ⟨by simp,?_,by simp⟩
    rintro _ k ⟨b,path,_⟩
    cases h.last (by simp) b path
  | Parameter | Missing | Private =>
    cases Result.ok_injective run
    refine ⟨by simp,?_,by simp⟩
    rintro _ k ⟨b,path,_⟩
    cases h.last (by simp) b path
  | Provider b =>
    have here := h.sound b rfl
    have lone : ∀ k, Paths g W false pub (Poss f) i n k → k = b := by
      intro k path
      cases h.last (by simp) k path
      rfl
    have wide : ∀ k, Paths g W false pub (Known f) i n k → k = b := fun k path =>
      lone k (path.mono id (fun _ _ h => .inl h.poss))
    obtain ⟨a,sum,run⟩ := returned run
    have read := (summary_iff).mp sum
    obtain ⟨⟨v,c1⟩,seen,run⟩ := returned run
    have same : v = a.direct := by
      unfold solve.Changes.observe at seen
      obtain ⟨⟨_,_⟩,_,seen⟩ := returned seen
      obtain ⟨q,_,seen⟩ := returned seen
      cases q
      · cases Result.ok_injective seen; rfl
      · obtain ⟨_,_,seen⟩ := returned seen
        cases Result.ok_injective seen; rfl
    subst v
    have known : ∀ k, Known f b k → a.direct = .Known k := by
      rintro k ⟨x,at_,eq⟩
      cases Option.some.inj (at_.symm.trans read)
      exact eq
    have poss : ∀ k, Poss f b k → a.direct = .Known k ∨ a.direct = .Pending := by
      rintro k ⟨x,at_,eq⟩
      cases Option.some.inj (at_.symm.trans read)
      exact eq
    simp only [uncurry_apply_pair] at run
    cases way : a.direct <;> rw [way] at run known poss <;> cases Result.ok_injective run
    · refine ⟨by simp,by simp,?_⟩
      rintro k ⟨x,path,next⟩
      cases wide x path
      cases known k next
    · rename_i id
      refine ⟨?_,?_,by simp⟩
      · rintro k eq
        cases eq
        exact ⟨b,here,a,read,way⟩
      · rintro _ k ⟨x,path,next⟩
        cases lone x path
        rcases poss k next with eq | eq <;> cases eq
        rfl
    all_goals
      refine ⟨by simp,?_,by simp⟩
      rintro _ k ⟨x,path,next⟩
      cases lone x path
      rcases poss k next with eq | eq <;> cases eq

/-- A step takes a public member of the namespace before it. -/
theorem Says.stepped {o o' : Open} {e : graph.Expression} {r w k x}
    (aligned : Aligned s.properties) (indexed : Lookup.Indexed g s) (table : Aligned f.offered)
    (read : g.nodes.val[n.val]? = some e) (term : e.term = .Dot r w k none x)
    (h : Says (Reach g (world g s f) false true (Known f) i r)
      (Reach g (world g s f) false true (Poss f) i r) o)
    (run : opens.Facts.open_step f g s n o = .ok o') :
    Says (Paths g (world g s f) false true (Known f) i n)
      (Paths g (world g s f) false true (Poss f) i n) o' := by
  have inside : ∀ {D c}, Paths g (world g s f) false true D i n c → ∃ b m p,
      Reach g (world g s f) false true D i r b ∧ Public g s.properties f.offered b w m ∧
      g.members.val[m.val]? = some p ∧ c = p.body := by
    intro D c path
    cases path with
    | grace skip => cases skip
    | head at_ other => cases Option.some.inj (at_.symm.trans read); rw [term] at other; cases other
    | block at_ other =>
      cases Option.some.inj (at_.symm.trans read)
      rw [term] at other
      cases other
    | step at_ other rest next has member =>
      cases Option.some.inj (at_.symm.trans read)
      rw [term] at other
      cases other
      rcases has with ⟨_,shown⟩ | ⟨bad,_⟩
      · exact ⟨_,_,_,⟨_,rest,next⟩,shown,member,rfl⟩
      · cases bad
  unfold opens.Facts.open_step at run
  cases o with
  | Pending =>
    cases Result.ok_injective run
    refine ⟨by simp,by simp,?_⟩
    intro k path
    obtain ⟨b,_,_,rest,_⟩ := inside path
    exact h.found b rest
  | Invalid | Parameter | Missing | Private =>
    cases Result.ok_injective run
    refine ⟨by simp,?_,by simp⟩
    intro _ k path
    obtain ⟨b,_,_,rest,_⟩ := inside path
    cases h.last (by simp) b rest
  | Provider b =>
    have lone : ∀ k, Reach g (world g s f) false true (Poss f) i r k → k = b := by
      intro k path
      cases h.last (by simp) k path
      rfl
    obtain ⟨e',at_,run⟩ := returned run
    cases Option.some.inj (((Admit.expr_iff ..).mp at_).symm.trans read)
    simp only [term] at run
    obtain ⟨out,shown⟩ := Lookup.shows aligned indexed table b w
    rw [shown.run aligned table,bind_ok] at run
    have same : ∀ m, Public g s.properties f.offered b w m → out = some m := fun m other =>
      Result.ok_injective ((shown.run aligned table).symm.trans
        (((public_iff table).mp other).run aligned table))
    cases out with
    | none =>
      have gone : ∀ k, ¬Paths g (world g s f) false true (Poss f) i n k := by
        intro k path
        obtain ⟨b',m,_,rest,has,_⟩ := inside path
        cases lone b' rest
        cases same m has
      obtain ⟨q,_,run⟩ := returned run
      cases flag : core.option.Option.is_some q <;> simp only [flag] at run <;>
        cases Result.ok_injective run <;>
        exact ⟨by simp,fun _ k path => absurd path (gone k),by simp⟩
    | some m =>
      obtain ⟨p,member,run⟩ := returned run
      have member := (Admit.property_iff ..).mp member
      cases Result.ok_injective run
      refine ⟨?_,?_,by simp⟩
      · rintro k eq
        cases eq
        obtain ⟨b',path,next⟩ := h.sound b rfl
        exact .step read term path next (.inl ⟨rfl,(public_iff table).mpr shown⟩) member
      · intro _ k path
        obtain ⟨b',m',p',rest,has,at_,eq⟩ := inside path
        cases lone b' rest
        cases same m' has
        cases Option.some.inj (at_.symm.trans member)
        rw [eq]

/-- The head of a target answers from its stored resolution. -/
theorem headed {o : Open} {e : graph.Expression} (read : g.nodes.val[n.val]? = some e)
    (ends : ∀ r w k x, e.term ≠ .Dot r w k none x)
    (fresh : ∀ w r, e.term = .Read w → f.references.val[n.val]? = some r →
      ∀ m, r.resolution = .Direct m ↔ W.see i w m)
    (run : opens.Facts.open_head f g n = .ok o) :
    Says (Paths g W false pub (Known f) i n) (Paths g W false pub (Poss f) i n) o := by
  have inside : ∀ {D c}, Paths g W false pub D i n c →
      (∃ w m p, e.term = .Read w ∧ W.see i w m ∧ g.members.val[m.val]? = some p ∧ c = p.body) ∨
        e.term = .Block c := by
    intro D c path
    cases path with
    | grace skip => cases skip
    | head at_ term see member =>
      cases Option.some.inj (at_.symm.trans read)
      exact .inl ⟨_,_,_,term,see,member,rfl⟩
    | block at_ term =>
      cases Option.some.inj (at_.symm.trans read)
      exact .inr term
    | step at_ term =>
      cases Option.some.inj (at_.symm.trans read)
      exact absurd term (ends _ _ _ _)
  unfold opens.Facts.open_head at run
  obtain ⟨e',at_,run⟩ := returned run
  cases Option.some.inj (((Admit.expr_iff ..).mp at_).symm.trans read)
  cases term : e.term with
  | Block b =>
    simp only [term] at run
    cases Result.ok_injective run
    refine ⟨?_,?_,by simp⟩
    · rintro k eq
      cases eq
      exact .block read term
    · intro _ k path
      rcases inside path with ⟨_,_,_,other,_⟩ | other <;> rw [term] at other <;> cases other
      rfl
  | Read w =>
    simp only [term] at run
    obtain ⟨r,ref,run⟩ := returned run
    have law := fresh w r term ((reference_iff).mp ref)
    have seen : ∀ {D c}, Paths g W false pub D i n c → ∃ m p, r.resolution = .Direct m ∧
        g.members.val[m.val]? = some p ∧ c = p.body := by
      intro D c path
      rcases inside path with ⟨w',m,p,other,see,member,eq⟩ | other
      · rw [term] at other
        cases other
        exact ⟨m,p,(law m).mpr see,member,eq⟩
      · rw [term] at other
        cases other
    cases way : r.resolution with
    | Direct m =>
      simp only [way] at run
      obtain ⟨p,member,run⟩ := returned run
      have member := (Admit.property_iff ..).mp member
      cases Result.ok_injective run
      refine ⟨?_,?_,by simp⟩
      · rintro k eq
        cases eq
        exact .head read term ((law m).mp way) member
      · intro _ k path
        obtain ⟨m',p',other,at_,eq⟩ := seen path
        rw [way] at other
        cases other
        cases Option.some.inj (at_.symm.trans member)
        rw [eq]
    | _ =>
      simp only [way] at run
      cases Result.ok_injective run
      refine ⟨by simp,?_,?_⟩
      · intro _ k path
        obtain ⟨_,_,other,_⟩ := seen path
        rw [way] at other
        cases other
      · intro k path
        obtain ⟨_,_,other,_⟩ := seen path
        rw [way] at other
        cases other
  | _ =>
    simp only [term] at run
    cases Result.ok_injective run
    refine ⟨by simp,?_,by simp⟩
    intro _ k path
    rcases inside path with ⟨_,_,_,other,_⟩ | other <;> rw [term] at other <;> cases other

end RustM4.Configured.SourceAnswering
