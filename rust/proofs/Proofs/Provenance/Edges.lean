import Relations.ReportPositions
import Relations.Host

/-! Every endpoint in a grammatical location comes from a token. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t : Token} {loc id : Span} {e b : Term} {f : Syntax.Form}
  {a : Syntax.Arm} {ns : List Message}

/-- The grammatical constructors take their endpoints either from a
token itself, or separately from two such spans. -/
def Edge (s : Source) (i : source.Offset) : Prop :=
  ∃ t ∈ s.rawTokens, i = t.span.start ∨ i = t.span.end

def AtEdges (s : Source) (x : Span) := Edge s x.start ∧ Edge s x.end
def HasEdges (s : Source) (o : Option Span) : Prop := ∀ x, o = some x → AtEdges s x
def Backed (s : Source) (t : Token) : Prop := AtEdges s t.span

def All {α : Type} (P : α → Prop) (xs : List α) := ∀ a ∈ xs, P a

variable {α β : Type} {x : α} {xs ys : List α} {P : α → Prop}

theorem nil (P : α → Prop) : All P [] := by simp [All]

theorem All.cons (a : P x) (h : All P xs) : All P (x::xs) := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl|e
  · exact a
  exact h _ e

theorem single (a : P x) : All P [x] := All.cons a (nil _)

theorem All.head (a : All P (x::xs)) : P x := a _ (by simp)

theorem All.tail (a : All P (x::xs)) : All P xs := fun _ h => a _ (.tail _ h)

theorem All.append (a : All P xs) (b : All P ys) : All P (xs++ys) :=
  fun x m => (List.mem_append.mp m).elim (a x) (b x)

theorem All.flat {f : α → List β} {Q : β → Prop} (a : All P xs)
    (b : ∀ x, P x → All Q (f x)) : All Q (xs.flatMap f) := by
  intro y m
  obtain ⟨x,mem,here⟩ := List.mem_flatMap.mp m
  exact b x (a x mem) y here

theorem All.atIndex {i : Nat} (h : All P xs) (get : xs[i]? = some x) : P x :=
  h _ (List.mem_of_getElem? get)

theorem token (mem : t ∈ s.rawTokens) : Backed s t :=
  ⟨⟨t,mem,.inl rfl⟩,t,mem,.inr rfl⟩

theorem AtEdges.join (a : AtEdges s loc) (b : AtEdges s id) : AtEdges s (across loc id) :=
  ⟨a.1,b.2⟩

theorem Backed.endOf (h : Backed s t) : AtEdges s (after t) := ⟨h.2,h.2⟩

theorem blank (s : Source) : HasEdges s none := by simp [HasEdges]

theorem AtEdges.present (h : AtEdges s loc) : HasEdges s (some loc) := by
  intro x eq;cases eq;exact h

theorem HasEdges.use {x : Option Span} (h : HasEdges s x) (a : AtEdges s loc) :
    AtEdges s (x.getD loc) := by
  cases x
  · exact a
  exact h _ rfl

structure PageOk (s : Source) : Prop where
  origin : ∀ i, s.word i ∈ s.rawTokens
  word : ∀ i, Backed s (s.word i)
  previous : ∀ i, Backed s (s.previous i)
  missed : ∀ i x, s.missed i = some x → Backed s x

theorem page {text ts ns profile} (h : Grammar.OnPage s text ts ns profile) : PageOk s := by
  have origin (i : Nat) : s.word i ∈ s.rawTokens := by
    have mem := List.mem_of_getElem? (s.page.position i)
    rw [←h.visible,Layout.significant] at mem
    exact h.raw.symm ▸ (List.mem_filter.mp mem).1
  have words (i : Nat) : Backed s (s.word i) := token (origin i)
  have gaps (i : Nat) (x : Token) (get : s.missed i = some x) : Backed s x := by
    unfold Source.missed at get
    cases eq : s.trivia[i]? with
    | none => simp [eq] at get
    | some row =>
      obtain ⟨j,o,n⟩ := row
      cases o <;> simp [eq] at get
      exact token (List.mem_of_getElem? get)
  refine ⟨origin,words,?_,gaps⟩
  intro i
  rw [Source.previous]
  split
  · cases h : s.missed i with
    | none => exact words _
    | some x => exact gaps _ x h
  exact words _

end

/-! Provenance of sites and potential blame locations, recursively through recovered trees. -/

section

def ModeAt (s : Source) : Syntax.NameKind → Prop
  | .collect id => AtEdges s id
  | _ => True

def NumberAt (s : Source) (n : Nat) :=
  ∃ t ∈ s.rawTokens, ∃ i, t.payload = .Number i ∧ i.val = n

def StringAt (s : Source) (loc : Span) (recovered : Bool) :=
  ∃ t ∈ s.rawTokens, t.kind = .StringLiteral ∧ t.payload = .Content loc ∧ t.fault.isSome = recovered

inductive PatAt (s : Source) : Pat → Prop where
  | bind {id m} : AtEdges s id → ModeAt s m → PatAt s (.bind id m)
  | hole {n} : PatAt s (.hole n)
  | num {a n id} : AtEdges s id → NumberAt s n → PatAt s (.num a n id)
  | string {body id} : AtEdges s id → (∃ r, StringAt s body r) → PatAt s (.string body id)
  | boolean {v id} : AtEdges s id → PatAt s (.boolean v id)
  | seq {ps loc} : (∀ x ∈ ps, PatAt s x) → HasEdges s loc → PatAt s (.seq ps loc)
  | list {ps loc} : (∀ x ∈ ps, PatAt s x) → HasEdges s loc → PatAt s (.list ps loc)

structure HeadAt (s : Source) (h : Syntax.Head) : Prop where
  patterns : All (PatAt s) h.parameters
  nameSpan : AtEdges s h.nameSpan
  headSpan : AtEdges s h.headSpan
  whole : AtEdges s h.whole
  marked : HasEdges s h.marked
  valid : h.parameters.countP matchesCollect ≤ 1

def SiteAt (s : Source) (site : Syntax.Site) :=
  HasEdges s site.extent ∧ HasEdges s site.written

mutual
  inductive TermAt (s : Source) : Term → Prop where
    | mk {f site} : FormAt s f → SiteAt s site → TermAt s (.mk f site)
  inductive FormAt (s : Source) : Syntax.Form → Prop where
    | num {i} : NumberAt s i → FormAt s (.num i)
    | string {id v} : StringAt s id v → FormAt s (.string id v)
    | boolean {v} : FormAt s (.boolean v)
    | empty : FormAt s .empty
    | resolve {id} : AtEdges s id → FormAt s (.resolve id)
    | placeholder : FormAt s .placeholder
    | load : FormAt s .load
    | grace {x b a} : TermAt s x → FormAt s (.grace x b a)
    | capture {xs} : (∀ x ∈ xs, TermAt s x) → FormAt s (.capture xs)
    | list {xs} : (∀ x ∈ xs, TermAt s x) → FormAt s (.list xs)
    | block {b} : ScopeAt s b → FormAt s (.block b)
    | call {f xs} : TermAt s f → (∀ x ∈ xs, TermAt s x) → FormAt s (.call f xs)
    | dot {a id} {xs : Option (List Term)} {f} : TermAt s a → AtEdges s id → (∀ x ∈ xs.getD [], TermAt s x) →
        TermAt s f → FormAt s (.dot a id xs f)
    | project {a xs} : TermAt s a → (∀ x ∈ xs, TermAt s x) → FormAt s (.project a xs)
    | spread {a star} : TermAt s a → AtEdges s star → FormAt s (.spread a star)
    | unary {op x} : TermAt s x → FormAt s (.unary op x)
    | binary {op x y} : TermAt s x → TermAt s y → FormAt s (.binary op x y)
    | comparison {a} {links : List Link} : TermAt s a → (∀ x ∈ links, TermAt s x.2) →
        FormAt s (.comparison a links)
  inductive ScopeAt (s : Source) : Syntax.Scope → Prop where
    | mk {os ds es written} : (∀ x ∈ os, TermAt s x) → (∀ d ∈ ds, DeclAt s d) →
        (∀ x ∈ es, TermAt s x) → ScopeAt s (.mk os ds es written)
  inductive DeclAt (s : Source) : Syntax.Declaration → Prop where
    | single {id b pub marker} :
        AtEdges s id → ScopeAt s b → HasEdges s marker → DeclAt s (.single id b pub marker)
    | clauses {group a rest} : ArmAt s a → (∀ b ∈ rest, ArmAt s b) →
        group.kind = Clauses.kind (a::rest) → HasEdges s group.marked → DeclAt s (.clauses group a rest)
    | assignment {i j ps b} :
        (∀ x ∈ ps, PatAt s x) → ScopeAt s b → DeclAt s (.assignment i j ps b)
  inductive ArmAt (s : Source) : Syntax.Arm → Prop where
    | mk {h b} : HeadAt s h → ScopeAt s b → ArmAt s (.mk h b)
end

def GroupAt (s : Source) (g : Group) := All (ArmAt s) g.arms

structure ItemsAt (s : Source) (x : Items) : Prop where
  opens : All (TermAt s) x.opens
  members : All (DeclAt s) x.declarations
  groups : All (GroupAt s) x.groups
  rows : All (TermAt s) x.rows

def NoteAt (s : Source) (m : Message) := HasEdges s m.location

/-- An ordinary trace may contain errors and warnings, but does not
contain a host limit. Only the last report of a stopped trace can be
a host refusal. -/
def Ordinary (s : Source) (m : Message) := NoteAt s m ∧ Host.noted m = Host.noneSet

def Terminated (s : Source) (p : Point) :=
  All (NoteAt s) p.notes ∧
  ∃ before last, p.notes = before ++ [last] ∧ All (Ordinary s) before ∧ Host.count (Host.noted last) = 1

theorem sites {s : Source} {ms : List Message} (h : All (Ordinary s) ms) :
    All (NoteAt s) ms := fun m a => (h m a).1

def LogAt (s : Source) (p : Point) :=
  All (Ordinary s) p.notes ∧ ∀ i, p.used = some i → Edge s i

theorem initialLog (s : Source) : LogAt s {} :=
  ⟨nil _,fun _ eq => nomatch eq⟩

end

end RustM3.Provenance
