import Proofs.M4.SourceAnsweringReads
import Proofs.M4.SourceAnsweringProviders

/-! What the solver has found stays found. This file states the invariant of
the solver and shows that each kind of step keeps it. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

/-- A body with a seat is one that the present operation settles. -/
def Seat (s : scope.Scopes) (i : graph.Instance) : Prop :=
  ∃ k, scope.Scopes.place s i = .ok (some k)

/-- A name that is ruled out for a level: a set of namespaces holds every known
one, is closed under the row of each reference that still waits, and gives the
targets of the level nobody who declares the name. -/
def Covered (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) (i : graph.Instance)
    (n : graph.Name) : Prop :=
  ∃ D : graph.Instance → graph.Instance → Prop,
    (∀ b c, Known f b c → D b c ∨ W.Barren c) ∧
    (∀ b, Seat s b → ∀ a r c, f.summaries.val[b.val]? = some a → a.direct = .Pending →
      a.row = some r → Reach g W true false D b r c → D b c) ∧
    (∀ t k, Target g i t → Reach g W false true D i t k → ∀ m, ¬W.has true k n m)

/-- The invariant of the solver. -/
structure Sound (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) : Prop where
  ready : Ready g s f
  same : world g s f = W
  provided : Aligned f.offers.provided
  absent : Aligned f.absent
  answers : Aligned f.offers.answers
  lists : ∀ (i : graph.Instance) a, f.summaries.val[i.val]? = some a →
    (Lookup.keys a).Nodup ∧ ∀ k, Entry f.offers.provided i k () ↔ k ∈ Lookup.keys a
  sure : ∀ i n r, Entry f.offers.answers i n r → Sure g s f i n r
  bare : ∀ (b : graph.Instance) a, f.summaries.val[b.val]? = some a → a.direct = .Pending →
    a.transparent = true ∧ a.has_input = false ∧ W.Barren b ∧ a.row.isSome = true
  own : ∀ (b : graph.Instance) a, f.summaries.val[b.val]? = some a → a.complete = false →
    a.direct = .Pending ∨ a.direct = .Known b
  plain : ∀ (b : graph.Instance) a n e, f.summaries.val[b.val]? = some a → a.row = some n →
    g.nodes.val[n.val]? = some e → ∀ o l r, e.term ≠ .Grace o l r
  opened : Opened g s W f
  reached : ∀ (i : graph.Instance) a, f.summaries.val[i.val]? = some a → ∀ k ∈ Lookup.keys a,
    ∃ t, Target g i t ∧ Reach g W false true (Known f) i t k
  covered : ∀ i n, Entry f.absent i n () → i ∈ s.order.val ∧ Covered g s W f i n

variable {g : graph.Graph} {s t : scope.Scopes} {W : World} {f x : Facts} {i : graph.Instance}

/-- No provider of a level shows a name that is ruled out. -/
theorem Sound.stocked (h : Sound g s W f) : Stocked g s f := by
  refine ⟨h.provided,h.absent,h.answers,h.lists,?_,h.sure⟩
  intro i n a out read k mem m show_
  obtain ⟨_,D,known,_,none⟩ := h.covered i n out
  obtain ⟨t,target,reach⟩ := h.reached i a read k mem
  have public_ : W.has true k n m := by
    rw [← h.same]
    exact .inl ⟨rfl,(public_iff h.ready.offered).mpr show_⟩
  rcases reach.mono (fun h => h) known with reach | barren
  · exact none t k target reach m public_
  · exact barren _ _ _ public_

/-- Only the inferred names of the scopes change. -/
theorem Sound.moved (h : Sound g s W f) (own : t.properties = s.properties)
    (order : t.order = s.order) (seats : ∀ b, Seat t b → Seat s b) (same : world g t f = W) :
    Sound g t W f where
  ready := ⟨by rw [own]; exact h.ready.properties,
    by
      intro i n m hit
      rw [own] at hit
      exact h.ready.indexed i n m hit,
    h.ready.offered,
    fun n v read => ⟨(h.ready.told n v read).1,fun k m show_ =>
      (h.ready.told n v read).2 k m ((shown_same own rfl).mpr show_)⟩⟩
  same := same
  provided := h.provided
  absent := h.absent
  answers := h.answers
  lists := h.lists
  sure i n r hit := by
    obtain ⟨a,read,⟨closed,ms,offers,eq⟩ | rest⟩ := h.sure i n r hit
    · exact ⟨a,read,.inl ⟨closed,ms,(offers_same own rfl).mp offers,eq⟩⟩
    · exact ⟨a,read,.inr rest⟩
  bare := h.bare
  own := h.own
  plain := h.plain
  opened := by
    intro i mem
    rw [order] at mem
    exact h.opened i mem
  reached := h.reached
  covered i n out := by
    obtain ⟨mem,D,one,two,three⟩ := h.covered i n out
    rw [order]
    exact ⟨mem,D,one,fun b seat => two b (seats b seat),three⟩

/-- A step that changes nothing that the proof reads keeps the invariant. -/
theorem Sound.calm (h : Sound g s W f) (k : Calm f x) : Sound g s W x := by
  have sum : ∀ {n : Nat} {a}, x.summaries.val[n]? = some a → ∃ b, f.summaries.val[n]? = some b ∧
      a.providers = b.providers ∧ a.closed = b.closed ∧ a.row = b.row ∧
      a.transparent = b.transparent ∧ a.complete = b.complete ∧ a.has_input = b.has_input ∧
      a.direct = b.direct := by
    intro n a read
    obtain ⟨b,old,eq⟩ := k.sum read
    simp only [core,Prod.mk.injEq] at eq
    exact ⟨b,old,eq⟩
  have back : ∀ {n : Nat} {b}, f.summaries.val[n]? = some b → ∃ a, x.summaries.val[n]? = some a ∧
      a.providers = b.providers ∧ a.closed = b.closed ∧ a.direct = b.direct := by
    intro n b read
    obtain ⟨a,new,eq⟩ := k.symm.sum read
    simp only [core,Prod.mk.injEq] at eq
    exact ⟨a,new,eq.1.symm,eq.2.1.symm,eq.2.2.2.2.2.2.symm⟩
  have known : ∀ b c, Known f b c ↔ Known x b c := by
    intro b c
    constructor
    · rintro ⟨a,read,eq⟩
      obtain ⟨a',new,_,_,same⟩ := back read
      exact ⟨a',new,same.trans eq⟩
    · rintro ⟨a,read,eq⟩
      obtain ⟨a',new,_,_,_,_,_,_,same⟩ := sum read
      exact ⟨a',new,same ▸ eq⟩
  have keyed : ∀ {a b : Summary}, a.providers = b.providers → Lookup.keys a = Lookup.keys b := by
    intro a b eq
    rw [Lookup.keys,eq,Lookup.keys]
  refine ⟨⟨h.ready.properties,h.ready.indexed,by rw [k.offered]; exact h.ready.offered,?_⟩,?_,
    by rw [k.offers]; exact h.provided,by rw [k.absent]; exact h.absent,
    by rw [k.offers]; exact h.answers,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n v read
    rw [k.offers] at read
    exact ⟨(h.ready.told n v read).1,fun j m show_ =>
      (h.ready.told n v read).2 j m ((shown_same rfl k.offered).mpr show_)⟩
  · rw [← h.same,world,world,k.prelude,k.offered]
  · intro i a read
    obtain ⟨b,old,eq,_⟩ := sum read
    rw [keyed eq,k.offers]
    exact h.lists i b old
  · intro i n r hit
    rw [k.offers] at hit
    obtain ⟨b,old,rest⟩ := h.sure i n r hit
    obtain ⟨a,new,one,two,_⟩ := back old
    refine ⟨a,new,?_⟩
    rw [one,two,k.absent]
    rcases rest with ⟨closed,ms,offers,eq⟩ | rest
    · exact .inl ⟨closed,ms,(offers_same rfl k.offered).mp offers,eq⟩
    · exact .inr rest
  · intro b a read wait
    obtain ⟨a',old,_,_,row,clear,_,input,direct⟩ := sum read
    rw [row,clear,input]
    exact h.bare b a' old (direct ▸ wait)
  · intro b a read no
    obtain ⟨a',old,_,_,_,_,complete,_,direct⟩ := sum read
    rw [direct]
    exact h.own b a' old (complete ▸ no)
  · intro b a n e read row
    obtain ⟨a',old,_,_,same,_⟩ := sum read
    exact h.plain b a' n e old (same ▸ row)
  · intro i mem t target r ref final j reach
    obtain ⟨q,old,_,eq⟩ := k.ref ref
    rw [← eq]
    refine h.opened i mem t target q old (eq ▸ final) j (reach.more (fun h => h) ?_)
    rintro b c ⟨a,read,kind⟩
    obtain ⟨a',new,_,_,_,_,_,_,same⟩ := sum read
    exact ⟨a',new,same ▸ kind⟩
  · intro i a read j mem
    obtain ⟨b,old,eq,_⟩ := sum read
    rw [keyed eq] at mem
    obtain ⟨t,target,reach⟩ := h.reached i b old j mem
    exact ⟨t,target,reach.more (fun h => h) fun b c => (known b c).mp⟩
  · intro i n out
    rw [k.absent] at out
    obtain ⟨mem,D,one,two,three⟩ := h.covered i n out
    refine ⟨mem,D,fun b c found => one b c ((known b c).mpr found),?_,three⟩
    intro b inside a r c read wait row
    obtain ⟨a',old,_,_,same,_,_,_,direct⟩ := sum read
    exact two b inside a' r c old (direct ▸ wait) (same ▸ row)

/-- New resolutions and final answers keep the invariant. -/
theorem Sound.stores (h : Sound g s W f) (k : Stores g s f x) (still : Unmoved f x) :
    Sound g s W x := by
  have stocked := k.stocked h.stocked
  have ready := k.ready h.ready
  obtain ⟨rs,t,eq,_,_⟩ := k
  refine ⟨ready,?_,stocked.provided,stocked.absent,stocked.answers,stocked.lists,stocked.sure,
    by rw [eq]; exact h.bare,by rw [eq]; exact h.own,by rw [eq]; exact h.plain,?_,
    by rw [eq]; exact h.reached,by rw [eq]; exact h.covered⟩
  · rw [← h.same,eq]
    rfl
  · intro i mem t target r ref final j reach
    have same := still t.val
    rw [ref] at same
    cases old : f.references.val[t.val]? with
    | none => simp [old] at same
    | some q =>
      simp only [old,Option.map_some,Option.some.injEq] at same
      rw [same]
      refine h.opened i mem t target q old (same ▸ final) j ?_
      rw [eq] at reach
      exact reach

private theorem written {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a b : α}
    (read : v.val[i.val]? = some a) (n : Nat) :
    (RustM3.write v i b).val[n]? = if n = i.val then some b else v.val[n]? := by
  have inside : i.val < v.val.length := (List.getElem?_eq_some_iff.mp read).1
  rw [RustM3.write_val,List.getElem?_set]
  by_cases eq : i.val = n
  · simp [eq,eq ▸ inside]
  · simp [eq,Ne.symm eq]

/-- A new list of providers keeps the invariant. -/
theorem Sound.listed (h : Sound g s W f) (k : Listing g s W f i x) : Sound g s W x := by
  obtain ⟨⟨rs,P,a,ps,shut,read,open_,eq,aligned,once,exactly,_,all⟩,opened⟩ := k
  have get : ∀ n : Nat, x.summaries.val[n]? =
      if n = i.val then some {a with providers := ps, closed := shut} else f.summaries.val[n]? := by
    intro n
    rw [eq]
    exact written read n
  have sum : ∀ {j : graph.Instance} {q}, x.summaries.val[j.val]? = some q →
      (j = i ∧ q = {a with providers := ps, closed := shut}) ∨
        (j ≠ i ∧ f.summaries.val[j.val]? = some q) := by
    intro j q new
    rw [get] at new
    split at new
    next same => exact .inl ⟨UScalar.eq_of_val_eq same,(Option.some.inj new).symm⟩
    next other => exact .inr ⟨fun same => other (by rw [same]),new⟩
  have known : ∀ b c, Known x b c ↔ Known f b c := by
    intro b c
    constructor
    · rintro ⟨q,new,same⟩
      rcases sum new with ⟨rfl,rfl⟩ | ⟨_,old⟩
      · exact ⟨a,read,same⟩
      · exact ⟨q,old,same⟩
    · rintro ⟨q,old,same⟩
      by_cases at_ : b = i
      · subst at_
        cases Option.some.inj (read.symm.trans old)
        exact ⟨{a with providers := ps, closed := shut},by rw [get,ite_eq_left rfl],same⟩
      · exact ⟨q,by rw [get,ite_eq_right (fun e => at_ (UScalar.eq_of_val_eq e))]; exact old,same⟩
  have same : x.offered = f.offered ∧ x.prelude = f.prelude ∧ x.absent = f.absent ∧
      x.offers.provided = P ∧ x.offers.answers = f.offers.answers ∧
      x.offers.declaring = f.offers.declaring := by
    rw [eq]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨offered,prelude_,absent,provided,answers,declaring⟩ := same
  refine ⟨⟨h.ready.properties,h.ready.indexed,by rw [offered]; exact h.ready.offered,?_⟩,?_,
    by rw [provided]; exact aligned,by rw [absent]; exact h.absent,
    by rw [answers]; exact h.answers,?_,?_,?_,?_,?_,opened,?_,?_⟩
  · intro n v told
    rw [declaring] at told
    exact ⟨(h.ready.told n v told).1,fun j m show_ =>
      (h.ready.told n v told).2 j m ((shown_same rfl offered).mpr show_)⟩
  · rw [← h.same,world,world,prelude_,offered]
  · intro j q new
    rw [provided]
    rcases sum new with ⟨rfl,rfl⟩ | ⟨other,old⟩
    · refine ⟨once,fun k => ?_⟩
      rw [exactly]
      constructor
      · rintro (before | ⟨_,mem⟩)
        · obtain ⟨t,target,reach⟩ := h.reached j a read k (((h.lists j a read).2 k).mp before)
          exact (all k).mpr ⟨t,target,reach⟩
        · exact mem
      · exact fun mem => .inr ⟨rfl,mem⟩
    · refine ⟨(h.lists j q old).1,fun k => ?_⟩
      rw [exactly,← (h.lists j q old).2 k]
      constructor
      · rintro (before | ⟨same,_⟩)
        · exact before
        · exact (other same).elim
      · exact .inl
  · intro j n r hit
    rw [answers] at hit
    obtain ⟨q,old,rest⟩ := h.sure j n r hit
    by_cases at_ : j = i
    · subst at_
      cases Option.some.inj (read.symm.trans old)
      refine ⟨_,by rw [get,ite_eq_left rfl],.inr ?_⟩
      rcases rest with ⟨closed,_⟩ | rest
      · rw [open_] at closed
        cases closed
      · rw [absent]
        exact rest
    · refine ⟨q,by rw [get,ite_eq_right (fun e => at_ (UScalar.eq_of_val_eq e))]; exact old,?_⟩
      rw [absent]
      rcases rest with ⟨closed,ms,offers,eq⟩ | rest
      · exact .inl ⟨closed,ms,(offers_same rfl offered).mp offers,eq⟩
      · exact .inr rest
  · intro j q new wait
    rcases sum new with ⟨rfl,rfl⟩ | ⟨_,old⟩
    · exact h.bare j a read wait
    · exact h.bare j q old wait
  · intro j q new no
    rcases sum new with ⟨rfl,rfl⟩ | ⟨_,old⟩
    · exact h.own j a read no
    · exact h.own j q old no
  · intro j q n e new row
    rcases sum new with ⟨rfl,rfl⟩ | ⟨_,old⟩
    · exact h.plain j a n e read row
    · exact h.plain j q n e old row
  · intro j q new k mem
    have more : ∀ {t}, Reach g W false true (Known f) j t k →
        Reach g W false true (Known x) j t k :=
      fun reach => reach.more (fun h => h) fun b c => (known b c).mpr
    rcases sum new with ⟨rfl,rfl⟩ | ⟨_,old⟩
    · obtain ⟨t,target,reach⟩ := (all k).mp mem
      exact ⟨t,target,more reach⟩
    · obtain ⟨t,target,reach⟩ := h.reached j q old k mem
      exact ⟨t,target,more reach⟩
  · intro j n out
    rw [absent] at out
    obtain ⟨mem,D,one,two,three⟩ := h.covered j n out
    refine ⟨mem,D,fun b c found => one b c ((known b c).mp found),?_,three⟩
    intro b inside q r c new wait row
    rcases sum new with ⟨rfl,rfl⟩ | ⟨_,old⟩
    · exact two b inside a r c read wait row
    · exact two b inside q r c old wait row

/-- One body may find its direct namespace. A waiting one becomes the body itself,
or a namespace that its row reaches. -/
structure Turned (g : graph.Graph) (W : World) (f : Facts) (i : graph.Instance) (x : Facts) :
    Prop where
  prelude : x.prelude = f.prelude
  offered : x.offered = f.offered
  absent : x.absent = f.absent
  offers : x.offers = f.offers
  refs : ∀ n : Nat, (x.references.val[n]?).map (fun r => (r.resolution,r.open)) =
    (f.references.val[n]?).map fun r => (r.resolution,r.open)
  sums : ∀ n : Nat, n ≠ i.val → (x.summaries.val[n]?).map core = (f.summaries.val[n]?).map core
  own : ∃ a b, f.summaries.val[i.val]? = some a ∧ x.summaries.val[i.val]? = some b ∧
    b.providers = a.providers ∧ b.closed = a.closed ∧ b.row = a.row ∧
    (a.direct ≠ .Pending → b.direct = a.direct) ∧
    (b.direct = .Pending → b.transparent = a.transparent ∧ b.has_input = false) ∧
    (b.complete = false → b.direct = .Pending ∨ b.direct = .Known i) ∧
    ∀ c, a.direct = .Pending → b.direct = .Known c →
      c = i ∨ ∃ r, a.row = some r ∧ Reach g W true false (Known f) i r c

/-- A direct namespace that is found keeps the invariant. A body without a seat
may only name itself. -/
theorem Sound.turned (h : Sound g s W f) (k : Turned g W f i x)
    (mem : Seat s i ∨ ∀ b, x.summaries.val[i.val]? = some b → b.direct = .Known i) :
    Sound g s W x := by
  obtain ⟨a,b,read,new,ps,shut,row,still,wait,open_,find⟩ := k.own
  have sum : ∀ {j : graph.Instance} {q}, x.summaries.val[j.val]? = some q →
      (j = i ∧ q = b) ∨ (j ≠ i ∧ ∃ p, f.summaries.val[j.val]? = some p ∧
        q.providers = p.providers ∧ q.closed = p.closed ∧ q.row = p.row ∧
        q.transparent = p.transparent ∧ q.complete = p.complete ∧ q.has_input = p.has_input ∧
        q.direct = p.direct) := by
    intro j q get
    by_cases at_ : j = i
    · subst at_
      exact .inl ⟨rfl,Option.some.inj (get.symm.trans new)⟩
    · refine .inr ⟨at_,?_⟩
      have same := k.sums j.val (fun e => at_ (UScalar.eq_of_val_eq e))
      rw [get] at same
      cases old : f.summaries.val[j.val]? with
      | none => simp [old] at same
      | some p =>
        simp only [old,Option.map_some,Option.some.injEq,core,Prod.mk.injEq] at same
        exact ⟨p,rfl,same⟩
  have back : ∀ {j : graph.Instance} {p}, f.summaries.val[j.val]? = some p →
      ∃ q, x.summaries.val[j.val]? = some q ∧ q.providers = p.providers ∧ q.closed = p.closed ∧
        (p.direct ≠ .Pending → q.direct = p.direct) := by
    intro j p get
    by_cases at_ : j = i
    · subst at_
      cases Option.some.inj (get.symm.trans read)
      exact ⟨b,new,ps,shut,still⟩
    · have same := k.sums j.val (fun e => at_ (UScalar.eq_of_val_eq e))
      rw [get] at same
      cases now : x.summaries.val[j.val]? with
      | none => simp [now] at same
      | some q =>
        simp only [now,Option.map_some,Option.some.injEq,core,Prod.mk.injEq] at same
        exact ⟨q,rfl,same.1,same.2.1,fun _ => same.2.2.2.2.2.2⟩
  have known : ∀ b c, Known f b c → Known x b c := by
    rintro b c ⟨p,get,eq⟩
    obtain ⟨q,now,_,_,same⟩ := back get
    exact ⟨q,now,(same (by simp [eq])).trans eq⟩
  have keyed : ∀ {a b : Summary}, a.providers = b.providers → Lookup.keys a = Lookup.keys b := by
    intro a b eq
    rw [Lookup.keys,eq,Lookup.keys]
  refine ⟨⟨h.ready.properties,h.ready.indexed,by rw [k.offered]; exact h.ready.offered,?_⟩,?_,
    by rw [k.offers]; exact h.provided,by rw [k.absent]; exact h.absent,
    by rw [k.offers]; exact h.answers,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n v told
    rw [k.offers] at told
    exact ⟨(h.ready.told n v told).1,fun j m show_ =>
      (h.ready.told n v told).2 j m ((shown_same rfl k.offered).mpr show_)⟩
  · rw [← h.same,world,world,k.prelude,k.offered]
  · intro j q get
    rw [k.offers]
    rcases sum get with ⟨rfl,rfl⟩ | ⟨_,p,old,eq,_⟩
    · rw [keyed ps]
      exact h.lists j a read
    · rw [keyed eq]
      exact h.lists j p old
  · intro j n r hit
    rw [k.offers] at hit
    obtain ⟨p,old,rest⟩ := h.sure j n r hit
    obtain ⟨q,now,one,two,_⟩ := back old
    refine ⟨q,now,?_⟩
    rw [one,two,k.absent]
    rcases rest with ⟨closed,ms,offers,eq⟩ | rest
    · exact .inl ⟨closed,ms,(offers_same rfl k.offered).mp offers,eq⟩
    · exact .inr rest
  · intro j q get pending
    rcases sum get with ⟨rfl,rfl⟩ | ⟨_,p,old,_,_,same,clear,_,input,direct⟩
    · have before : a.direct = .Pending := by
        by_contra no
        exact no ((still no).symm.trans pending)
      obtain ⟨one,_,three,four⟩ := h.bare j a read before
      obtain ⟨clear,none⟩ := wait pending
      exact ⟨clear.trans one,none,three,row ▸ four⟩
    · rw [same,clear,input]
      exact h.bare j p old (direct ▸ pending)
  · intro j q get no
    rcases sum get with ⟨rfl,rfl⟩ | ⟨_,p,old,_,_,_,_,complete,_,direct⟩
    · exact open_ no
    · rw [direct]
      exact h.own j p old (complete ▸ no)
  · intro j q n e get at_
    rcases sum get with ⟨rfl,rfl⟩ | ⟨_,p,old,_,_,same,_⟩
    · exact h.plain j a n e read (row ▸ at_)
    · exact h.plain j p n e old (same ▸ at_)
  · intro j inside t target r ref final l reach
    have same := k.refs t.val
    rw [ref] at same
    cases old : f.references.val[t.val]? with
    | none => simp [old] at same
    | some q =>
      simp only [old,Option.map_some,Option.some.injEq,Prod.mk.injEq] at same
      rw [same.2]
      refine h.opened j inside t target q old (same.2 ▸ final) l (reach.more (fun h => h) ?_)
      rintro b c ⟨p,get,kind⟩
      rcases sum get with ⟨rfl,rfl⟩ | ⟨_,q,old,_,_,_,_,_,_,direct⟩
      · refine ⟨a,read,?_⟩
        by_cases before : a.direct = .Pending
        · exact .inr before
        · exact still before ▸ kind
      · exact ⟨q,old,direct ▸ kind⟩
  · intro j q get l held
    have more : ∀ {t}, Reach g W false true (Known f) j t l →
        Reach g W false true (Known x) j t l :=
      fun reach => reach.more (fun h => h) known
    rcases sum get with ⟨rfl,rfl⟩ | ⟨_,p,old,eq,_⟩
    · rw [keyed ps] at held
      obtain ⟨t,target,reach⟩ := h.reached j a read l held
      exact ⟨t,target,more reach⟩
    · rw [keyed eq] at held
      obtain ⟨t,target,reach⟩ := h.reached j p old l held
      exact ⟨t,target,more reach⟩
  · intro j n out
    rw [k.absent] at out
    obtain ⟨inside,D,one,two,three⟩ := h.covered j n out
    refine ⟨inside,D,?_,?_,three⟩
    · rintro b' c ⟨q,get,eq⟩
      rcases sum get with ⟨rfl,rfl⟩ | ⟨_,p,old,_,_,_,_,_,_,direct⟩
      · by_cases before : a.direct = .Pending
        · rcases find c before eq with rfl | ⟨r,row,reach⟩
          · exact .inr (h.bare c a read before).2.2.1
          rcases mem with seat | self
          · rcases reach.mono (fun h => h) one with reach | barren
            · exact .inl (two b' seat a r c read before row reach)
            · exact .inr barren
          · cases (self q new).symm.trans eq
            exact .inr (h.bare b' a read before).2.2.1
        · exact one b' c ⟨a,read,(still before).symm.trans eq⟩
      · exact one b' c ⟨p,old,direct ▸ eq⟩
    · intro b' at_ q r c get pending line
      rcases sum get with ⟨rfl,rfl⟩ | ⟨_,p,old,_,_,same,_,_,_,direct⟩
      · have before : a.direct = .Pending := by
          by_contra no
          exact no ((still no).symm.trans pending)
        exact two b' at_ a r c read before (row ▸ line)
      · exact two b' at_ p r c old (direct ▸ pending) (same ▸ line)

end RustM4.Configured.SourceAnswering
