import Proofs.ExtendRead
import Proofs.Depth.Visit

/-! Frame rule for open arena slots and completed syntax. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

/-! A continuation may finish its own row or signature after a child
returns. Its open slots have no influence on the reading of a finished
child. Nodes are immutable, so the set of writable places has no node
case. -/

inductive Slot where
  | items (i : Usize)
  | links (i : Usize)
  | body (i : Usize)
  | patterns (i : Usize)
  | group (i : Usize)

abbrev Mask := Slot → Prop

def protect (r : Mask) (k : Slot) : Mask := fun z => r z ∨ z = k

def existsAt (t : raw.Tree) : Mask
  | .items i => i.val < t.bundles.val.length
  | .links i => i.val < t.links.val.length
  | .body i => i.val < t.bodies.val.length
  | .patterns i => i.val < t.patterns.val.length
  | .group i => i.val < t.groups.val.length

structure Holds (t : raw.Tree) (r : Mask) (u : raw.Tree) : Prop where
  nodes : Includes t.nodes u.nodes
  bundles : ∀ ⦃i : Usize⦄ ⦃v⦄, t.bundles.val[i.val]? = some v → ¬ r (.items i) →
    u.bundles.val[i.val]? = some v
  links : ∀ ⦃i : Usize⦄ ⦃v⦄, t.links.val[i.val]? = some v → ¬ r (.links i) →
    u.links.val[i.val]? = some v
  bodies : ∀ ⦃i : Usize⦄ ⦃v⦄, t.bodies.val[i.val]? = some v → ¬ r (.body i) →
    u.bodies.val[i.val]? = some v
  patterns : ∀ ⦃i : Usize⦄ ⦃v⦄, t.patterns.val[i.val]? = some v → ¬ r (.patterns i) →
    u.patterns.val[i.val]? = some v
  groups : ∀ ⦃i : Usize⦄ ⦃v⦄, t.groups.val[i.val]? = some v → ¬ r (.group i) →
    u.groups.val[i.val]? = some v

def Stable (r : Mask) (t : raw.Tree) (f : raw.Tree → Prop) : Prop :=
  ∀ ⦃u⦄, Holds t r u → f u

def Saved (r : Mask) (t : raw.Tree) (q : Query) (d : Data) :=
  Stable r t fun u => Reads u q d

variable {r l : Mask} {t u v : raw.Tree} {f : raw.Tree → Prop} {q : Query} {d : Data}

theorem Holds.now (t : raw.Tree) (r : Mask) : Holds t r t :=
  ⟨fun _ _ h => h,fun _ _ h _ => h,fun _ _ h _ => h,fun _ _ h _ => h,
    fun _ _ h _ => h,fun _ _ h _ => h⟩

theorem Holds.keep (h : Holds t r u) (a : ∀ k, existsAt t k → l k → r k) (g : Holds u l v) :
    Holds t r v := by
  constructor
  · exact fun _ _ prev => g.nodes (h.nodes prev)
  all_goals
    intro i x prev free
    have le := (List.getElem?_eq_some_iff.mp prev).choose
    first
    | exact g.bundles (h.bundles prev free) (fun b => free (a _ le b))
    | exact g.links (h.links prev free) (fun b => free (a _ le b))
    | exact g.bodies (h.bodies prev free) (fun b => free (a _ le b))
    | exact g.patterns (h.patterns prev free) (fun b => free (a _ le b))
    | exact g.groups (h.groups prev free) (fun b => free (a _ le b))

theorem Stable.get (s : Stable r t f) : f t := s (Holds.now _ _)

theorem Saved.read (s : Saved r t q d) : Reads t q d := s (Holds.now _ _)

theorem Stable.weaken (s : Stable r t f) (h : Holds t r u)
    (a : ∀ k, existsAt t k → l k → r k) : Stable l u f :=
  fun _ g => s (h.keep a g)

theorem Stable.after (s : Stable r t f) (h : Holds t r u) : Stable r u f :=
  s.weaken h (fun _ _ b => b)

theorem Stable.close (s : Stable (protect r k) t f) : Stable r t f :=
  s.weaken (Holds.now _ _) (fun _ _ b => .inl b)

theorem Stable.openFresh (s : Stable r t f) (free : ¬ existsAt t k) : Stable (protect r k) t f :=
  s.weaken (Holds.now _ _) (by
    rintro z h (e|rfl)
    · exact e
    contradiction)

theorem supports (h : Extends t u) (r : Mask) : Holds t r u :=
  ⟨h.nodes,fun _ _ g _ => h.bundles g,fun _ _ g _ => h.links g,fun _ _ g _ => h.bodies g,
    fun _ _ g _ => h.patterns g,fun _ _ g _ => h.groups g⟩

theorem Stable.grow (s : Stable r t f) (h : Extends t u) : Stable r u f := s.after (supports h r)

end

/-! The live cursor and diagnostic journal at a boundary of a grammar derivation. -/

section

open diagnostics lexer reader Grammar

structure SourceFile where
  text : Text
  cap : Usize
  profile : Profile
  s : Source
  initial : Parser
  ds : List Diagnostic
  start : Start text cap profile s initial ds

def SourceFile.limit (w : SourceFile) := min w.cap.val 1000

theorem platform : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]

def reserved (d : Message) : Bool := match d with
  | ⟨.simple .ReservedLoad _,_,.Error⟩ => true
  | _ => false

structure Journal (w : SourceFile) (r : Mask) (t : raw.Tree) (p : Point) (v : Reader) : Prop where
  history : ∃ log, Stable r t (fun u => List.Forall₂ (ReportOf u) log p.notes) ∧
    Retains v.notes (w.ds ++ log) w.limit
  first : p.reserved = v.first_reserved
  count : v.reserved.val = p.notes.countP reserved

structure Cursor (w : SourceFile) (p : Point) (v : Reader) : Prop where
  tape : v.tape = w.initial.input.tape
  clock : v.at.val = p.index
  limit : p.index ≤ w.s.page.words.length
  budget : v.maximum.val = w.s.budget
  depth : v.nesting.val = p.nesting
  fits : p.nesting ≤ w.s.budget
  opens : ∃ cs, Recovery.Matches v.owed cs ∧ cs.map Recovery.expected = p.expected
  covered : p.expected.length ≤ p.nesting
  literal : v.recovered_literals.val = p.literals
  spent : p.literals ≤ p.index
  standIn : v.fill = p.used
  owned : v.owned = p.owned
  separated : v.reported = p.separated

structure At (w : SourceFile) (r : Mask) (t : raw.Tree) (p : Point) (v : Reader) : Prop
    extends Cursor w p v, Journal w r t p v where
  live : v.stopped = false

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

theorem Cursor.real (h : Cursor w p v) : Realizes w.s v.tape := by
  rw [h.tape]
  exact w.start.syntaxPage

theorem Cursor.light (h : Cursor w p v) : p.index ≤ 2097152 :=
  h.limit.trans (w.start.short.trans w.start.bound)

theorem Cursor.le (h : Cursor w p v) : v.at.val ≤ v.tape.end.val := by
  rw [h.clock,h.real.last]
  exact h.limit

theorem Journal.change (h : Journal w r t p v) (f : Holds t r u) :
    Journal w r u p v := by
  obtain ⟨ds,all,ok⟩ := h.history
  exact ⟨⟨ds,all.after f,ok⟩,h.first,h.count⟩

theorem At.change (h : At w r t p v) (f : Holds t r u) :
    At w r u p v := ⟨h.toCursor,h.toJournal.change f,h.live⟩

theorem entry (w : SourceFile) (r : Mask) : At w r w.initial.tree {} w.initial.input := by
  have clean := w.start.clean
  have held := w.start.capacity
  rw [w.start.first]
  refine ⟨⟨rfl,rfl,Nat.zero_le _,?_,rfl,Nat.zero_le _,⟨[],clean,rfl⟩,Nat.le_refl _,rfl,
    Nat.le_refl _,rfl,rfl,rfl⟩,⟨⟨[],fun _ _ => .nil,?_⟩,rfl,rfl⟩,rfl⟩
  · rw [w.start.location.limit]
    cases w.profile <;> simp [Recovery.initial,Recovery.allowance,ceiling,RustM3.sub_val]
  simpa [Recovery.initial,SourceFile.limit] using held

end

/-! Structural-work bounds in terms of the completed syntax. -/

section

open diagnostics lexer reader Grammar

variable {w : SourceFile} {a : Point}

/-! The structural pass enumerates each child once per edge. The number
of visits is independent of the inherited height and blame. -/

def mass (a : Spine) : Nat := (route 0 none a).length
def bulk (xs : List Spine) : Nat := (routes 0 none xs).length

mutual
  theorem countRoute (d : Nat) (loc : Option source.Span) (a : Spine) :
      (route d loc a).length = mass a := by
    cases a with
    | join w s m xs =>
      simp only [mass,route,List.length_cons]
      rw [countRoutes (d+w) (s.or loc) xs,countRoutes (0+w) (s.or none) xs]
  theorem countRoutes (d : Nat) (loc : Option source.Span) (xs : List Spine) :
      (routes d loc xs).length = bulk xs := by
    cases xs with
    | nil => rfl
    | cons a xs =>
      simp only [bulk,routes,List.length_append]
      rw [countRoute d loc a,countRoutes d loc xs]
      rfl
end

theorem join_mass (w loc missing children) :
    mass (.join w loc missing children) = 1 + bulk children := by
  simp [mass,route,countRoutes, Nat.add_comm]

theorem bulk_nil : bulk [] = 0 := by simp [bulk,routes]

theorem bulk_cons (a xs) : bulk (a::xs) = mass a + bulk xs := by
  simp [bulk,routes,mass]

theorem bulk_append (xs ys) : bulk (xs ++ ys) = bulk xs + bulk ys := by
  induction xs with
  | nil => simp [bulk_nil]
  | cons a xs ih => simp [bulk_cons,ih,Nat.add_assoc]

def amount (e : Term) := mass (walk e)
def amounts (xs : List Term) := bulk (terms xs)
def scopeAmount (s : Syntax.Scope) := bulk (contents s)

theorem termAmount (f s) : amount (.mk f s) = 1 + bulk (beneath f) := by
  simp [amount,walk,join_mass]

theorem positive (e : Term) : 0 < amount e := by
  cases e; simp [termAmount]

theorem totalAmount (xs : List Term) : amounts xs = (xs.map amount).sum := by
  induction xs <;> simp_all [amounts,terms,bulk_cons,bulk_nil,amount]

theorem underlying_le (a : Term) : amount (underlying a) ≤ amount a := by
  induction a using underlying.induct with
  | case1 x _ _ ih =>
    rw [underlying,termAmount,beneath,bulk_cons,bulk_nil]
    change amount (underlying x) ≤ 1 + (amount x + 0)
    omega
  | case2 e h => rw [underlying.eq_def];split <;> grind

end

/-! The ordered diagnostic history is stable even if an enclosing frame later updates its open slots. Reserved-name errors are counted separately for recovery. -/

section

open diagnostics lexer reader Grammar

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

def Space (w : SourceFile) (p : Point) (k := 1) :=
  w.ds.length + p.notes.length + k ≤ Usize.max

theorem Journal.trace (h : Journal w r t p v) (space : Space w p) :
    ∃ log, Stable r t (fun u => List.Forall₂ (ReportOf u) log p.notes) ∧
      Retains v.notes (w.ds ++ log) w.limit ∧ (w.ds ++ log).length < Usize.max := by
  obtain ⟨ds,messages,ret⟩ := h.history
  exact ⟨ds,messages,ret,by simpa [Space,messages.get.length_eq] using space⟩

theorem countReports {actual notes} (h : List.Forall₂ (ReportOf t) actual notes) :
    actual.countP errorBit = notes.countP recoverable + notes.countP reserved := by
  induction h with
  | nil => rfl
  | @cons d m _ _ note _ ih =>
    have bit : errorBit d = isError m := by cases note;rfl
    have one : (isError m).toNat = (recoverable m).toNat + (reserved m).toNat := by
      cases m with
      | mk d l s => cases d with
        | simple why _ =>
          cases why <;> simp [recoverable,reserved,isError]
          cases s <;> rfl
        | _ => simp [recoverable,reserved]
    simp only [List.countP_cons,bit]
    cases e : isError m <;> cases k : recoverable m <;> cases l : reserved m <;>
      simp [e,k,l] at one ⊢ <;> omega

theorem Journal.errors (h : Journal w r t p v) :
    v.notes.errors.val = w.ds.countP errorBit + p.errors + v.reserved.val := by
  obtain ⟨ds,messages,ret⟩ := h.history
  simp [ret.errors,List.countP_append,countReports messages.get,Point.errors,h.count,Nat.add_assoc]

theorem Journal.recovery (h : Journal w r t p v) :
    ∃ k, Reader.recovery_errors v = .ok k ∧ k.val = w.ds.countP errorBit + p.errors := by
  refine ⟨_,rfl,?_⟩
  simp [sub_val,h.errors]

def said (p : Point) (msg : Message) := {p with notes := p.notes ++ [msg]}

theorem Journal.snoc {log n actual msg} (h : Journal w r t p v)
    (earlier : Stable r t (fun u => List.Forall₂ (ReportOf u) log p.notes))
    (current : Stable r t (fun u => ReportOf u actual msg))
    (kept : Retains n ((w.ds ++ log) ++ [actual]) w.limit)
    (newCount : z.reserved.val = v.reserved.val + (reserved msg).toNat)
    (first : a.reserved = z.first_reserved) (notes : z.notes = n)
    (appended : a.notes = p.notes ++ [msg]) : Journal w r t a z := by
  refine ⟨⟨log ++ [actual],?_,?_⟩,first,?_⟩
  · intro u carry
    rw [appended]
    exact Depth.concatenate (earlier carry) (.cons (current carry) .nil)
  · rw [notes,←List.append_assoc];exact kept
  simp [newCount,h.count,appended,List.countP_append]
  cases reserved msg <;> simp

theorem At.report {d : Detail} {what : Problem} (h : At w r t p v)
    (space : Space w p) (site : source.Span)
    (rel : Stable r t (fun u => Refers u what d))
    (normal : reserved ⟨d,some site,.Error⟩ = false) :
    ∃ n, Reader.error v what site = .ok {v with notes := n} ∧
      At w r t (said p ⟨d,some site,.Error⟩) {v with notes := n} := by
  obtain ⟨log,stable,held,room⟩ := h.trace space
  obtain ⟨n,get,kept⟩ := Recovery.error held room what site
  simp only [Recovery.reports,h.live,Bool.false_eq_true,ite_false] at kept
  refine ⟨n,get,?_,?_,h.live⟩
  · exact {h.toCursor with }
  exact h.toJournal.snoc (msg := ⟨d,some site,.Error⟩) stable
    (fun _ g => .recorded (rel g)) kept (by simp [normal]) h.first rfl rfl

theorem At.issue (h : At w r t p v) (space : Space w p) (why : Problem)
    (site : source.Span) (plain : Plain why := by trivial)
    (usual : reserved (Grammar.report why site plain) = false := by rfl) :
    ∃ n, Reader.error v why site = .ok {v with notes := n} ∧
      At w r t (said p (Grammar.report why site plain)) {v with notes := n} :=
  h.report space site (fun _ _ => .plain plain) usual

theorem At.warning {d : Detail} {what : Problem} (h : At w r t p v)
    (space : Space w p) (site : source.Span)
    (rel : Stable r t (fun u => Refers u what d))
    (normal : reserved ⟨d,some site,.Warning⟩ = false) :
    ∃ n, Reader.warn v what site = .ok {v with notes := n} ∧
      At w r t (said p ⟨d,some site,.Warning⟩) {v with notes := n} := by
  obtain ⟨log,stable,held,room⟩ := h.trace space
  obtain ⟨n,get,kept⟩ := Recovery.warn held room what site
  simp only [Recovery.reports,h.live,Bool.false_eq_true,ite_false] at kept
  refine ⟨n,get,?_,?_,h.live⟩
  · exact {h.toCursor with }
  exact h.toJournal.snoc (msg := ⟨d,some site,.Warning⟩) stable
    (fun _ g => .recorded (rel g)) kept (by simp [normal]) h.first rfl rfl

end

end RustM3.Driver
