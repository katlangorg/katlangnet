import Proofs.M4.SourceSettlingSole
import Proofs.M4.SourceSettlingQuiet
import Proofs.M4.SourceScheduledSettlementTrace
import Proofs.M4.SourceScheduledResolutionOpening
import Proofs.M4.SourceParserActions

/-! Follow the scope builder through a program whose expressions have one
holder each. A waiting task names a stored place and an entered level. A part
of a recorded expression is recorded, or a task for it still waits. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel Ownership
open SourceScheduledTables (Shape)
open SourceScheduledChecks (onward Upward)
open SourceImage.Discovery (Job target)

/-- The builder has recorded this expression. -/
def Seen (s : scope.Scopes) (n : graph.Node) : Prop := ∃ r, s.sites.val[n.val]? = some (some r)

/-- What a level was entered by is stored. -/
def Seat (g : graph.Graph) : scope.Ingress → Prop
  | .Member m => m.val < g.members.val.length
  | .Block n => n.val < g.nodes.val.length
  | .Inline n => n.val < g.nodes.val.length
  | _ => True

/-- The next level on the way up, when the site of an inline block is known. -/
private def Above (s : scope.Scopes) (l : scope.Level) (o : Option graph.Instance) : Prop :=
  match l.ingress with
  | none => False
  | some (.Inline n) => ∃ r, s.sites.val[n.val]? = some (some r) ∧ o = some r.owner
  | some _ => o = l.parent

/-- Entered levels up to the top. -/
private inductive Tower (s : scope.Scopes) : Nat → Option graph.Instance → Prop
  | top (k : Nat) : Tower s k none
  | up {k : Nat} {i : graph.Instance} {l o} (read : s.levels.val[i.val]? = some l)
      (above : Above s l o) (rest : Tower s k o) : Tower s (k+1) (some i)

private structure Later (s t : scope.Scopes) : Prop where
  levels : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.ingress ≠ none →
    ∃ u, t.levels.val[i.val]? = some u ∧ u.ingress = l.ingress ∧ u.parent = l.parent
  sites : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
    t.sites.val[n.val]? = some (some r)

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {bodies : graph.Instance → Prop} {nodes side : graph.Node → Prop}
  {up : graph.Node → Option Job} {write : graph.Instance → Option graph.Member}
  {root i : graph.Instance} {n : graph.Node}

private theorem Above.taken {l o} (h : Above s l o) : l.ingress ≠ none := by
  intro eq
  simp [Above,eq] at h

private theorem Above.stay {l u o} (h : Above s l o) (keep : Later s t)
    (one : u.ingress = l.ingress) (two : u.parent = l.parent) : Above t u o := by
  unfold Above at h ⊢
  rw [one,two]
  split at h
  · exact h
  · obtain ⟨r,read,eq⟩ := h
    exact ⟨r,keep.sites _ _ read,eq⟩
  · exact h

private theorem Tower.stay {k o} (h : Tower s k o) (keep : Later s t) : Tower t k o := by
  induction h with
  | top => exact .top _
  | up read above _ ih =>
    obtain ⟨u,new,one,two⟩ := keep.levels _ _ read above.taken
    exact .up new (above.stay keep one two) ih

private theorem Tower.upward {k o} (h : Tower s k o) : Upward s k o := by
  induction h with
  | top => exact .top _
  | @up _ _ l o read above _ ih =>
    refine .up read ?_
    have : onward s l = o := by
      unfold Above at above
      unfold onward
      split at above
      · exact above.elim
      · next eq =>
        obtain ⟨r,site,rfl⟩ := above
        simp only [eq,site]
      · next e free eq =>
        rw [eq]
        cases e <;> first | exact above.symm | exact (free _ rfl).elim
    rwa [this]

private theorem Tower.low {k} (h : Tower s k (some i)) : i.val < s.levels.val.length := by
  cases h with
  | up read => exact (List.getElem?_eq_some_iff.mp read).choose

private theorem Tower.taken {k} (h : Tower s k (some i)) : hasParent s i := by
  cases h with
  | up read above => exact ⟨_,read,above.taken⟩

/-- A waiting task stays inside the part, below entered levels. -/
private def Due (g : graph.Graph) (bodies : graph.Instance → Prop) (nodes side : graph.Node → Prop)
    (s : scope.Scopes) : scope.Task → Prop
  | .Enter e => bodies e.body ∧ Seat g e.ingress ∧ (∃ k, Tower s k (some e.parent)) ∧
      ∀ n, e.ingress = .Inline n → ∃ r k, s.sites.val[n.val]? = some (some r) ∧
        Tower s k (some r.owner)
  | .Visit n r => (nodes n ∨ side n) ∧ ∃ k, Tower s k (some r.owner)
  | .Children n r _ => (nodes n ∨ side n) ∧ (∃ k, Tower s k (some r.owner)) ∧ Seen s n

/-- What the builder has done so far, with the tasks that still wait. -/
private structure Walk (g : graph.Graph) (p : prelude.Prelude) (root : Option graph.Instance)
    (bodies : graph.Instance → Prop) (s : scope.Scopes) (ts : Jobs) : Prop where
  seats : ∀ l ∈ s.levels.val, ∀ e, l.ingress = some e → Seat g e
  idle : ∀ l ∈ s.levels.val, l.ingress = none → l.parent = none ∧ l.written.val = []
  entered : ∀ (i : graph.Instance), hasParent s i → ∃ k, Tower s k (some i)
  parents : ∀ l ∈ s.levels.val, ∀ i : graph.Instance, l.parent = some i →
    i.val < s.levels.val.length
  outer : ∃ k, Tower s k (some p.owner)
  listed : ∀ i : graph.Instance, hasParent s i → i ∈ s.order.val ∨ i = p.owner ∨ i = p.math
  first : ∀ i, root = some i → i ∈ s.order.val ∨ i = p.owner ∨ i = p.math ∨
    ∃ e, scope.Task.Enter e ∈ ts ∧ e.body = i
  owned : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → i ≠ p.owner → i ≠ p.math →
    l.written.val ≠ [] → bodies i ∧ Ownership.Written g i l.written.val
  placed : ∀ n, Seen s n → Placed s n
  back : ∀ n, Placed s n → Seen s n
  rows : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → i ≠ p.owner → i ≠ p.math →
    ∀ r ∈ l.written.val, Seen s r.value ∨ ∃ o, scope.Task.Visit r.value o ∈ ts
  parts : ∀ (n : graph.Node) e es (k : Nat) x, Seen s n → g.nodes.val[n.val]? = some e →
    children g e.term = some es → es[k]? = some x → Seen s x.1 ∨
      (∃ o, scope.Task.Visit x.1 o ∈ ts) ∨ ∃ o i, scope.Task.Children n o i ∈ ts ∧ i.val ≤ k

private theorem Due.stay {x : scope.Task} (h : Due g bodies nodes side s x) (keep : Later s t) :
    Due g bodies nodes side t x := by
  cases x with
  | Enter e =>
    obtain ⟨inside,seat,⟨k,tower⟩,inner⟩ := h
    refine ⟨inside,seat,⟨k,tower.stay keep⟩,fun n eq => ?_⟩
    obtain ⟨r,j,site,above⟩ := inner n eq
    exact ⟨r,j,keep.sites _ _ site,above.stay keep⟩
  | Visit n r =>
    obtain ⟨inside,k,tower⟩ := h
    exact ⟨inside,k,tower.stay keep⟩
  | Children n r i =>
    obtain ⟨inside,⟨k,tower⟩,r',seen⟩ := h
    exact ⟨inside,⟨k,tower.stay keep⟩,r',keep.sites _ _ seen⟩

private theorem bare {o k m rs} (rows : Woven g o [] [] k m rs) : rs = [] := by
  cases rows
  rfl

private theorem ended {o k rs} (rows : Consecutive o k [] rs) : rs = [] := by
  cases rows
  rfl

/-- A family writes no row. -/
private theorem unwritten (part : Sole g bodies nodes side up write) (shape : Shape g)
    (here : bodies i) {a} (body : g.bodies.val[i.val]? = some a) (kind : a.kind = .Family) {rows}
    (w : Ownership.Written g i rows) : rows = [] := by
  obtain ⟨b,read,stead⟩ := part.body i here
  cases Option.some.inj (body.symm.trans read)
  obtain ⟨c,ns,j,left,right,again,output,weave,rest,rfl⟩ := w
  cases Option.some.inj (body.symm.trans again)
  obtain ⟨z,zero,nil⟩ := shape.empty
  obtain ⟨v,at_,rfl⟩ := output
  rw [(shape.direct _ (List.mem_of_getElem? body)).1 kind] at at_
  cases Option.some.inj (at_.symm.trans zero)
  rw [nil,stead.family kind] at weave
  rw [nil,List.drop_nil] at rest
  rw [bare weave,ended rest]
  rfl

/-- A written row is an output of the body or of one of its right sides. -/
private theorem consecutive {o : graph.Instance} {k : Nat} {xs : List graph.Node}
    {rs : List scope.Row} (rows : Consecutive o k xs rs) : ∀ r ∈ rs, r.value ∈ xs := by
  induction rows with
  | endAt => simp
  | next _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih r hit)

private theorem woven (part : Sole g bodies nodes side up write) {o ns ms k m rs}
    (free : ∀ n ∈ ns, nodes n) (rows : Woven g o ns ms k m rs) :
    (∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p ∧ bodies p.body) →
      ∀ r ∈ rs, nodes r.value := by
  induction rows with
  | nil => simp
  | skip _ _ _ _ ih => exact fun all => ih fun m hit => all m (List.mem_cons_of_mem _ hit)
  | @holder m p a ms i j rows n row rhs member body _ stored tail _ ih =>
    intro all r hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact free _ (List.mem_of_mem_drop (List.mem_of_mem_take (consecutive tail r hit)))
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨q,again,inside⟩ := all m List.mem_cons_self
      cases Option.some.inj (member.symm.trans again)
      obtain ⟨b,read,stead⟩ := part.body _ inside
      cases Option.some.inj (body.symm.trans read)
      obtain ⟨v,at_,_,each⟩ := stead.output
      obtain ⟨w,also,rfl⟩ := stored
      cases Option.some.inj (at_.symm.trans also)
      exact (each x mem).1
    exact ih (fun m hit => all m (List.mem_cons_of_mem _ hit)) r hit

/-- Every written row is an expression of the part. -/
theorem written_inside (part : Sole g bodies nodes side up write) (here : bodies i) {rs}
    (rows : Ownership.Written g i rs) : ∀ r ∈ rs, nodes r.value := by
  obtain ⟨a,body,stead⟩ := part.body i here
  obtain ⟨c,ns,k,left,right,again,⟨v,row,rfl⟩,mixed,tail,rfl⟩ := rows
  cases Option.some.inj (body.symm.trans again)
  obtain ⟨w,same,_,free⟩ := stead.output
  cases Option.some.inj (row.symm.trans same)
  intro r hit
  rcases List.mem_append.mp hit with hit | hit
  · exact woven part (fun n hit => (free n hit).1) mixed (fun m mem => by
      obtain ⟨p,read,good,_⟩ := stead.members m mem
      exact ⟨p,read,good⟩) r hit
  exact (free _ (List.mem_of_mem_drop (consecutive tail r hit))).1

/-- The parts of a visited expression stay inside. -/
private theorem below_inside (part : Sole g bodies nodes side up write) {n : graph.Node}
    (here : nodes n ∨ side n) {e es} (read : g.nodes.val[n.val]? = some e)
    (order : children g e.term = some es) :
    (∀ x ∈ es, nodes x.1 ∨ side x.1) ∧ ∀ i, e.term = .Block i → bodies i := by
  rcases here with here | here
  · obtain ⟨e',xs,again,same,_,parts,blocks⟩ := part.node n here
    cases Option.some.inj (read.symm.trans again)
    cases Option.some.inj (order.symm.trans same)
    refine ⟨fun x hit => ?_,blocks⟩
    by_cases beside : x.2 = .inr .Fallback
    · exact .inr ((parts x hit).1 beside)
    exact .inl ((parts x hit).2 beside).1
  obtain ⟨e',again,shape⟩ := part.side n here
  cases Option.some.inj (read.symm.trans again)
  rcases shape with ⟨k,eq⟩ | ⟨o,left,right,eq,inner⟩
  · rw [eq] at order ⊢
    cases Option.some.inj order
    exact ⟨by simp,fun i h => by cases h⟩
  rw [eq] at order ⊢
  cases Option.some.inj order
  exact ⟨by simpa [tagged] using .inr inner,fun i h => by cases h⟩

private theorem dropped {entry x ts} (old : Walk g p entry bodies s (x :: ts))
    (visits : ∀ n o, x = .Visit n o → Seen s n)
    (kids : ∀ n o i, x = .Children n o i → ∀ e es (k : Nat) y, g.nodes.val[n.val]? = some e →
      children g e.term = some es → es[k]? = some y → i.val ≤ k → False)
    (enters : ∀ e, x = .Enter e → hasParent s e.body) : Walk g p entry bodies s ts := by
  refine ⟨old.seats,old.idle,old.entered,old.parents,old.outer,old.listed,fun i eq => ?_,old.owned,
    old.placed,old.back,fun i l read one two r hit => ?_,fun n e es k y seen read order at_ => ?_⟩
  · rcases old.first i eq with h | h | h | ⟨e,mem,same⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    rcases List.mem_cons.mp mem with head | rest
    · subst same
      rcases old.listed _ (enters e head.symm) with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      exact .inr (.inr (.inl h))
    exact .inr (.inr (.inr ⟨e,rest,same⟩))
  · refine (old.rows i l read one two r hit).elim .inl ?_
    rintro ⟨o,mem⟩
    rcases List.mem_cons.mp mem with head | rest
    · exact .inl (visits _ _ head.symm)
    exact .inr ⟨o,rest⟩
  rcases old.parts n e es k y seen read order at_ with h | ⟨o,mem⟩ | ⟨o,i,mem,le⟩
  · exact .inl h
  · rcases List.mem_cons.mp mem with head | rest
    · exact .inl (visits _ _ head.symm)
    exact .inr (.inl ⟨o,rest⟩)
  rcases List.mem_cons.mp mem with head | rest
  · exact (kids _ _ _ head.symm e es k y read order at_ le).elim
  exact .inr (.inr ⟨o,i,rest,le⟩)

private theorem address_fst (x : graph.Node × walk.Position) : (address x).1 = x.1 := by
  obtain ⟨x,pos⟩ := x
  cases pos <;> rfl

private theorem advance {entry x ts t us} (part : Sole g bodies nodes side up write)
    (shape : Shape g) (old : Walk g p entry bodies s (x :: ts))
    (due : ∀ y ∈ x :: ts, Due g bodies nodes side s y) (event : Event g p s ts x t us) :
    Walk g p entry bodies t us ∧ ∀ y ∈ us, Due g bodies nodes side t y := by
  have first := due x List.mem_cons_self
  have rest : ∀ y ∈ ts, Due g bodies nodes side s y :=
    fun y hit => due y (List.mem_cons_of_mem _ hit)
  cases event with
  | @shared e l seen taken =>
    exact ⟨dropped old (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun e' h => by cases h; exact ⟨l,seen,taken⟩),rest⟩
  | @present n o r seen =>
    exact ⟨dropped old (fun _ _ h => by cases h; exact ⟨o,seen⟩) (fun _ _ _ h => by cases h)
      (fun _ h => by cases h),rest⟩
  | @last n e xs r i read order done =>
    refine ⟨dropped old (fun _ _ h => by cases h) ?_ (fun _ h => by cases h),rest⟩
    intro n' o i' h e' es k y read' order' at_ le
    cases h
    cases Option.some.inj (read.symm.trans read')
    cases Option.some.inj (order.symm.trans order')
    have := (List.getElem?_eq_some_iff.mp at_).choose
    have := List.getElem?_eq_none_iff.mp done
    omega
  | @child n e xs x pos r i j read order index next =>
    obtain ⟨inside,tower,seen⟩ := first
    have mem := List.mem_of_getElem? index
    have good := (below_inside part inside read order).1 _ mem
    rw [address_fst] at good
    refine ⟨⟨old.seats,old.idle,old.entered,old.parents,old.outer,old.listed,fun i eq => ?_,
      old.owned,old.placed,old.back,fun i l read one two r hit => ?_,
      fun n' e' es k y seen' read' order' at_ => ?_⟩,fun y hit => ?_⟩
    · refine (old.first i eq).imp id fun h => h.imp id fun h => h.imp id ?_
      rintro ⟨e,mem,same⟩
      rcases List.mem_cons.mp mem with head | rest
      · cases head
      exact ⟨e,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest),same⟩
    · refine (old.rows i l read one two r hit).imp id ?_
      rintro ⟨o,mem⟩
      rcases List.mem_cons.mp mem with head | rest
      · cases head
      exact ⟨o,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest)⟩
    · rcases old.parts n' e' es k y seen' read' order' at_ with h | ⟨o,mem⟩ | ⟨o,i',mem,le⟩
      · exact .inl h
      · rcases List.mem_cons.mp mem with head | rest
        · cases head
        exact .inr (.inl ⟨o,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest)⟩)
      rcases List.mem_cons.mp mem with head | rest
      · cases head
        cases Option.some.inj (read.symm.trans read')
        cases Option.some.inj (order.symm.trans order')
        by_cases same : i.val = k
        · rw [← same,index] at at_
          cases Option.some.inj at_
          rw [address_fst]
          exact .inr (.inl ⟨_,List.mem_cons_self⟩)
        exact .inr (.inr ⟨_,j,List.mem_cons_of_mem _ List.mem_cons_self,by omega⟩)
      exact .inr (.inr ⟨o,i',List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest),le⟩)
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨good,tower⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨inside,tower,seen⟩
    exact rest y hit
  | @occurrence n e l r _ next read free here bound record =>
    obtain ⟨inside,k,tower⟩ := first
    obtain ⟨v,added,levels⟩ := record.levels
    have low := (List.getElem?_eq_some_iff.mp here).choose
    have room := (List.getElem?_eq_some_iff.mp free).choose
    have mine : t.levels.val[r.owner.val]? = some {l with occurrences := v} := by
      rw [levels,List.getElem?_set_self low]
    have far : ∀ i : Nat, i ≠ r.owner.val → t.levels.val[i]? = s.levels.val[i]? := by
      intro i ne
      rw [levels,List.getElem?_set_ne (Ne.symm ne)]
    have siteN : t.sites.val[n.val]? = some (some r) := by
      rw [record.sites,List.getElem?_set_self room]
    have keep : Later s t := by
      constructor
      · intro i l' read seen
        by_cases same : i.val = r.owner.val
        · rw [same,here] at read
          cases Option.some.inj read
          exact ⟨{l with occurrences := v},by rw [same]; exact mine,rfl,rfl⟩
        exact ⟨l',(far _ same).trans read,rfl,rfl⟩
      intro m r' read
      by_cases same : n.val = m.val
      · rw [← same,free] at read
        cases read
      rw [record.sites,List.getElem?_set_ne same,read]
    have backward : ∀ (i : graph.Instance) l', t.levels.val[i.val]? = some l' →
        ∃ o, s.levels.val[i.val]? = some o ∧ o.ingress = l'.ingress ∧ o.parent = l'.parent ∧
          o.written = l'.written := by
      intro i l' read
      by_cases same : i.val = r.owner.val
      · rw [same,mine] at read
        cases Option.some.inj read
        exact ⟨l,by rw [same]; exact here,rfl,rfl,rfl⟩
      rw [far _ same] at read
      exact ⟨l',read,rfl,rfl,rfl⟩
    have memberLevel : ∀ l' ∈ t.levels.val, ∃ o ∈ s.levels.val, o.ingress = l'.ingress ∧
        o.parent = l'.parent ∧ o.written = l'.written := by
      intro l' mem
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact ⟨l',mem,rfl,rfl,rfl⟩
      exact ⟨l,List.mem_of_getElem? here,rfl,rfl,rfl⟩
    have size : t.levels.val.length = s.levels.val.length := by rw [levels,List.length_set]
    have seenBack : ∀ m, Seen t m → m = n ∨ Seen s m := by
      rintro m ⟨r',read⟩
      by_cases same : n.val = m.val
      · exact .inl (UScalar.eq_of_val_eq same.symm)
      rw [record.sites,List.getElem?_set_ne same] at read
      exact .inr ⟨r',read⟩
    have placedOn : ∀ m, Placed s m → Placed t m := by
      rintro m ⟨l',mem,hit⟩
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
      by_cases same : i = r.owner.val
      · rw [same,here] at get
        cases Option.some.inj get
        exact ⟨_,List.mem_of_getElem? mine,by
          change m ∈ v.val
          rw [added]
          exact List.mem_append_left _ hit⟩
      exact ⟨l',List.mem_of_getElem? ((far _ same).trans get),hit⟩
    have parentKept : ∀ i, hasParent t i → hasParent s i := by
      rintro i ⟨l',read,seen⟩
      obtain ⟨o,old',one,_⟩ := backward i l' read
      exact ⟨o,old',one ▸ seen⟩
    refine ⟨⟨fun l' mem e' eq => ?_,fun l' mem none => ?_,fun i taken => ?_,
      fun l' mem i eq => ?_,?_,fun i taken => ?_,fun i eq => ?_,fun i l' read one two ne => ?_,
      fun m seen => ?_,fun m hit => ?_,fun i l' read one two r' hit => ?_,
      fun m e' es k' y seen read' order at_ => ?_⟩,fun y hit => ?_⟩
    · obtain ⟨o,old',one,_⟩ := memberLevel l' mem
      exact old.seats o old' e' (one.trans eq)
    · obtain ⟨o,old',one,two,three⟩ := memberLevel l' mem
      rw [← two,← three]
      exact old.idle o old' (one.trans none)
    · obtain ⟨k,tower⟩ := old.entered i (parentKept i taken)
      exact ⟨k,tower.stay keep⟩
    · obtain ⟨o,old',_,two,_⟩ := memberLevel l' mem
      rw [size]
      exact old.parents o old' i (two.trans eq)
    · obtain ⟨k,tower⟩ := old.outer
      exact ⟨k,tower.stay keep⟩
    · rw [record.order]
      exact old.listed i (parentKept i taken)
    · rw [record.order]
      refine (old.first i eq).imp id fun h => h.imp id fun h => h.imp id ?_
      rintro ⟨e,mem,same⟩
      rcases List.mem_cons.mp mem with head | rest
      · cases head
      exact ⟨e,List.mem_cons_of_mem _ rest,same⟩
    · obtain ⟨o,old',_,_,three⟩ := backward i l' read
      rw [← three] at ne ⊢
      exact old.owned i o old' one two ne
    · rcases seenBack m seen with rfl | seen
      · exact ⟨_,List.mem_of_getElem? mine,by
          change m ∈ v.val
          simp [added]⟩
      exact placedOn m (old.placed m seen)
    · obtain ⟨l',mem,hit⟩ := hit
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · obtain ⟨r',read⟩ := old.back m ⟨l',mem,hit⟩
        exact ⟨r',keep.sites _ _ read⟩
      change m ∈ v.val at hit
      rw [added] at hit
      rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨r',read⟩ := old.back m ⟨l,List.mem_of_getElem? here,hit⟩
        exact ⟨r',keep.sites _ _ read⟩
      cases List.mem_singleton.mp hit
      exact ⟨r,siteN⟩
    · obtain ⟨o,old',_,_,three⟩ := backward i l' read
      rw [← three] at hit
      rcases old.rows i o old' one two r' hit with ⟨r'',seen⟩ | ⟨o',mem⟩
      · exact .inl ⟨r'',keep.sites _ _ seen⟩
      rcases List.mem_cons.mp mem with head | rest
      · cases head
        exact .inl ⟨_,siteN⟩
      exact .inr ⟨o',List.mem_cons_of_mem _ rest⟩
    · rcases seenBack m seen with rfl | seen
      · cases Option.some.inj (read.symm.trans read')
        unfold continues at bound
        split at bound
        · next b form =>
          rw [form] at order
          cases Option.some.inj order
          simp at at_
        cases Option.some.inj bound
        exact .inr (.inr ⟨r,0#usize,List.mem_cons_self,by simp⟩)
      rcases old.parts m e' es k' y seen read' order at_ with ⟨r'',h⟩ | ⟨o,mem⟩ | ⟨o,i,mem,le⟩
      · exact .inl ⟨r'',keep.sites _ _ h⟩
      · rcases List.mem_cons.mp mem with head | rest
        · cases head
          exact .inl ⟨_,siteN⟩
        exact .inr (.inl ⟨o,List.mem_cons_of_mem _ rest⟩)
      rcases List.mem_cons.mp mem with head | rest
      · cases head
      exact .inr (.inr ⟨o,i,List.mem_cons_of_mem _ rest,le⟩)
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold continues at bound
      split at bound
      · next b form =>
        obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp bound
        have target := (below_inside part inside read (es := []) (by rw [form]; rfl)).2 b form
        have spot := (List.getElem?_eq_some_iff.mp read).choose
        obtain ⟨j,outer⟩ := old.outer
        unfold below
        split
        · refine ⟨target,spot,⟨j,outer.stay keep⟩,fun m eq => ?_⟩
          cases eq
          exact ⟨r,k,siteN,tower.stay keep⟩
        exact ⟨target,spot,⟨k,tower.stay keep⟩,fun m eq => by cases eq⟩
      cases Option.some.inj bound
      exact ⟨inside,⟨k,tower.stay keep⟩,r,siteN⟩
    exact (rest y hit).stay keep
  | @openLevel e a l outer _ jobs slot _ registered =>
    obtain ⟨inside,seat,⟨k,tower⟩,inner⟩ := first
    obtain ⟨v,w,cs,_,_,levels,rows,work⟩ := registered.placed
    have low := (List.getElem?_eq_some_iff.mp slot.level).choose
    have apart : (container s e).val ≠ e.body.val :=
      fun same => slot.separate (UScalar.eq_of_val_eq same.symm)
    have mine : t.levels.val[e.body.val]? = some (layer l e a p v w s.earlier outer t.order) := by
      rw [levels,List.getElem?_set_ne apart,List.getElem?_set_self low]
    have near : t.levels.val[(container s e).val]? = some {outer with children := cs} := by
      rw [levels,List.getElem?_set_self (by
        rw [List.length_set]
        exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)]
    have far : ∀ i : Nat, i ≠ e.body.val → i ≠ (container s e).val →
        t.levels.val[i]? = s.levels.val[i]? := by
      intro i one two
      rw [levels,List.getElem?_set_ne (Ne.symm two),List.getElem?_set_ne (Ne.symm one)]
    have size : t.levels.val.length = s.levels.val.length := by
      rw [levels,List.length_set,List.length_set]
    have keep : Later s t := by
      constructor
      · intro i l' read seen
        by_cases one : i.val = e.body.val
        · rw [one,slot.level] at read
          cases Option.some.inj read
          exact (seen slot.unset).elim
        by_cases two : i.val = (container s e).val
        · rw [two,slot.ancestor] at read
          cases Option.some.inj read
          exact ⟨{outer with children := cs},by rw [two]; exact near,rfl,rfl⟩
        exact ⟨l',(far _ one two).trans read,rfl,rfl⟩
      intro m r read
      rwa [registered.sites]
    have backward : ∀ (i : graph.Instance) l', t.levels.val[i.val]? = some l' → i ≠ e.body →
        ∃ o, s.levels.val[i.val]? = some o ∧ o.ingress = l'.ingress ∧ o.parent = l'.parent ∧
          o.written = l'.written ∧ o.occurrences = l'.occurrences := by
      intro i l' read ne
      have one : i.val ≠ e.body.val := fun h => ne (UScalar.eq_of_val_eq h)
      by_cases two : i.val = (container s e).val
      · rw [two,near] at read
        cases Option.some.inj read
        exact ⟨outer,by rw [two]; exact slot.ancestor,rfl,rfl,rfl,rfl⟩
      rw [far _ one two] at read
      exact ⟨l',read,rfl,rfl,rfl,rfl⟩
    have memberLevel : ∀ l' ∈ t.levels.val,
        l' = layer l e a p v w s.earlier outer t.order ∨ ∃ o ∈ s.levels.val,
          o.ingress = l'.ingress ∧ o.parent = l'.parent ∧ o.written = l'.written := by
      intro l' mem
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact .inr ⟨l',mem,rfl,rfl,rfl⟩
        exact .inl rfl
      exact .inr ⟨outer,List.mem_of_getElem? slot.ancestor,rfl,rfl,rfl⟩
    have lexicalTower : ∃ k, Tower s k (some (lexical p e a)) := by
      unfold lexical
      split
      · exact old.outer
      exact ⟨k,tower⟩
    have own : ∃ k, Tower t k (some e.body) := by
      by_cases inline : ∃ n, e.ingress = .Inline n
      · obtain ⟨n,eq⟩ := inline
        obtain ⟨r,j,site,above⟩ := inner n eq
        refine ⟨j+1,.up mine ?_ (above.stay keep)⟩
        unfold Above layer
        simp only [eq]
        exact ⟨r,keep.sites _ _ site,rfl⟩
      obtain ⟨j,above⟩ := lexicalTower
      refine ⟨j+1,.up mine ?_ (above.stay keep)⟩
      unfold Above layer
      dsimp only
      split
      · next eq => cases eq
      · next eq => exact (inline ⟨_,Option.some.inj eq⟩).elim
      rfl
    have seenSame : ∀ m, Seen t m ↔ Seen s m := by
      intro m
      unfold Seen
      rw [registered.sites]
    have occMine : (layer l e a p v w s.earlier outer t.order).occurrences = l.occurrences := rfl
    have placedOn : ∀ m, Placed s m → Placed t m := by
      rintro m ⟨l',mem,hit⟩
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
      by_cases one : i = e.body.val
      · rw [one,slot.level] at get
        cases Option.some.inj get
        exact ⟨_,List.mem_of_getElem? mine,hit⟩
      by_cases two : i = (container s e).val
      · rw [two,slot.ancestor] at get
        cases Option.some.inj get
        exact ⟨_,List.mem_of_getElem? near,hit⟩
      exact ⟨l',List.mem_of_getElem? ((far _ one two).trans get),hit⟩
    have placedBack : ∀ m, Placed t m → Placed s m := by
      rintro m ⟨l',mem,hit⟩
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact ⟨l',mem,hit⟩
        exact ⟨l,List.mem_of_getElem? slot.level,hit⟩
      exact ⟨outer,List.mem_of_getElem? slot.ancestor,hit⟩
    have parentKept : ∀ i, hasParent t i → i = e.body ∨ hasParent s i := by
      rintro i ⟨l',read,seen⟩
      by_cases same : i = e.body
      · exact .inl same
      obtain ⟨o,old',one,_⟩ := backward i l' read same
      exact .inr ⟨o,old',one ▸ seen⟩
    have queued : ∀ y ∈ jobs, Due g bodies nodes side t y := by
      obtain ⟨b,body,stead⟩ := part.body e.body inside
      cases Option.some.inj (slot.body.symm.trans body)
      intro y new
      unfold adopted at work
      split at work
      · next family =>
        obtain ⟨len,each⟩ := work
        obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp new
        have low := len ▸ (List.getElem?_eq_some_iff.mp at_).choose
        have cap := low.trans_le a.arms.property
        obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = j := ⟨Usize.ofNatCore j (by
          simp [Usize.max,Usize.numBits] at cap ⊢
          omega),rfl⟩
        cases Option.some.inj (at_.symm.trans (each w _ (List.getElem?_eq_getElem low)))
        exact ⟨stead.arms family _ (List.getElem_mem low),trivial,⟨k,tower.stay keep⟩,
          fun n eq => by cases eq⟩
      next kind =>
      obtain ⟨_,⟨w',stored,rfl⟩,rfl⟩ := work
      rcases List.mem_append.mp new with front | row
      · rcases List.mem_append.mp front with head | prop
        · obtain ⟨n,mem,rfl⟩ := List.mem_map.mp head
          obtain ⟨u,again,each⟩ := stead.opens
          cases Option.some.inj (stored.symm.trans again)
          exact ⟨.inl (each n mem),own⟩
        obtain ⟨m,mem,made⟩ := List.mem_filterMap.mp prop
        obtain ⟨q,read,made⟩ := Option.bind_eq_some_iff.mp made
        obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
        split at made
        · cases made
        cases Option.some.inj made
        obtain ⟨_,again,good,_⟩ := stead.members m mem
        cases Option.some.inj (read.symm.trans again)
        exact ⟨good,(List.getElem?_eq_some_iff.mp read).choose,own,fun n eq => by cases eq⟩
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
      exact ⟨.inl (written_inside part inside rows r mem),own⟩
    have rowed : ∀ r ∈ v.val, ∃ o, scope.Task.Visit r.value o ∈ jobs := by
      intro r hit
      unfold adopted at work
      split at work
      · next family =>
        rw [unwritten part shape inside slot.body family rows] at hit
        cases hit
      obtain ⟨_,_,rfl⟩ := work
      exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨r,hit,rfl⟩)⟩
    refine ⟨⟨fun l' mem e' eq => ?_,fun l' mem none => ?_,fun i taken => ?_,
      fun l' mem i eq => ?_,?_,fun i taken => ?_,fun i eq => ?_,fun i l' read one two ne => ?_,
      fun m seen => ?_,fun m hit => ?_,fun i l' read one two r' hit => ?_,
      fun m e' es k' y seen read' order at_ => ?_⟩,fun y hit => ?_⟩
    · rcases memberLevel l' mem with rfl | ⟨o,old',one,_⟩
      · cases Option.some.inj eq
        exact seat
      exact old.seats o old' e' (one.trans eq)
    · rcases memberLevel l' mem with rfl | ⟨o,old',one,two,three⟩
      · cases none
      rw [← two,← three]
      exact old.idle o old' (one.trans none)
    · rcases parentKept i taken with rfl | taken
      · exact own
      obtain ⟨k,tower⟩ := old.entered i taken
      exact ⟨k,tower.stay keep⟩
    · rw [size]
      rcases memberLevel l' mem with rfl | ⟨o,old',_,two,_⟩
      · cases Option.some.inj eq
        obtain ⟨_,above⟩ := lexicalTower
        exact above.low
      exact old.parents o old' i (two.trans eq)
    · obtain ⟨k,tower⟩ := old.outer
      exact ⟨k,tower.stay keep⟩
    · rw [registered.order]
      rcases parentKept i taken with rfl | taken
      · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
      exact (old.listed i taken).imp (List.mem_append_left _) id
    · rw [registered.order]
      rcases old.first i eq with h | h | h | ⟨e',mem,same⟩
      · exact .inl (List.mem_append_left _ h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      rcases List.mem_cons.mp mem with head | rest
      · cases head
        subst same
        exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
      exact .inr (.inr (.inr ⟨e',List.mem_append_right _ rest,same⟩))
    · by_cases same : i = e.body
      · subst same
        rw [mine] at read
        cases Option.some.inj read
        exact ⟨inside,rows⟩
      obtain ⟨o,old',_,_,three,_⟩ := backward i l' read same
      rw [← three] at ne ⊢
      exact old.owned i o old' one two ne
    · exact placedOn m (old.placed m ((seenSame m).mp seen))
    · exact (seenSame m).mpr (old.back m (placedBack m hit))
    · by_cases same : i = e.body
      · subst same
        rw [mine] at read
        cases Option.some.inj read
        obtain ⟨o,mem⟩ := rowed r' hit
        exact .inr ⟨o,List.mem_append_left _ mem⟩
      obtain ⟨o,old',_,_,three,_⟩ := backward i l' read same
      rw [← three] at hit
      refine (old.rows i o old' one two r' hit).imp (seenSame _).mpr ?_
      rintro ⟨o',mem⟩
      rcases List.mem_cons.mp mem with head | rest
      · cases head
      exact ⟨o',List.mem_append_right _ rest⟩
    · rcases old.parts m e' es k' y ((seenSame m).mp seen) read' order at_ with
        h | ⟨o,mem⟩ | ⟨o,i,mem,le⟩
      · exact .inl ((seenSame _).mpr h)
      · rcases List.mem_cons.mp mem with head | rest
        · cases head
        exact .inr (.inl ⟨o,List.mem_append_right _ rest⟩)
      rcases List.mem_cons.mp mem with head | rest
      · cases head
      exact .inr (.inr ⟨o,i,List.mem_append_right _ rest,le⟩)
    rcases List.mem_append.mp hit with new | hit
    · exact queued y new
    exact (rest y hit).stay keep

private theorem trace {entry xs ts} (part : Sole g bodies nodes side up write) (shape : Shape g)
    (start : Walk g p entry bodies s xs) (due : ∀ y ∈ xs, Due g bodies nodes side s y)
    (path : Prefix g p s xs t ts) :
    Walk g p entry bodies t ts ∧ ∀ y ∈ ts, Due g bodies nodes side t y := by
  induction path with
  | refl => exact ⟨start,due⟩
  | next _ event ih => exact advance part shape ih.1 ih.2 event

private theorem begun {base math entry ts} (outer : Outer g p base math)
    (start : Initial s g p base math)
    (root : ∀ i, entry = some i → ∃ e, scope.Task.Enter e ∈ ts ∧ e.body = i) :
    Walk g p entry bodies s ts := by
  obtain ⟨l,u,v,blank,free,unset,none,_,levels⟩ := start.levels
  have bound := (List.getElem?_eq_some_iff.mp outer.bindings.1).choose
  have offset := (List.getElem?_eq_some_iff.mp outer.module.1).choose
  have ne : p.math.val ≠ p.owner.val := fun h => outer.separate (UScalar.eq_of_val_eq h.symm)
  have top : s.levels.val[p.owner.val]? = some {l with
      parent := .none, ingress := some .Prelude, signature := 0#usize, written := u} := by
    rw [levels,List.getElem?_set_ne ne,List.getElem?_set_self (by simpa using bound)]
  have module : s.levels.val[p.math.val]? = some {l with
      parent := some p.owner, ingress := some .Math, signature := 0#usize, written := v} := by
    rw [levels,List.getElem?_set_self (by simpa using offset)]
  have tower : Tower s 1 (some p.owner) := .up top (by unfold Above; rfl) (.top 0)
  have size : s.levels.val.length = g.bodies.val.length := by simp [levels]
  have cases' : ∀ l' ∈ s.levels.val, l' = l ∨
      s.levels.val[p.owner.val]? = some l' ∨ s.levels.val[p.math.val]? = some l' := by
    intro l' mem
    have old := mem
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact .inl (List.eq_of_mem_replicate mem)
      exact .inr (.inl top)
    exact .inr (.inr module)
  have other : ∀ (i : graph.Instance) l', s.levels.val[i.val]? = some l' → i ≠ p.owner →
      i ≠ p.math → l' = l := by
    intro i l' read one two
    rw [levels,List.getElem?_set_ne fun h => two (UScalar.eq_of_val_eq h.symm),
      List.getElem?_set_ne fun h => one (UScalar.eq_of_val_eq h.symm)] at read
    exact List.eq_of_mem_replicate (List.mem_of_getElem? read)
  have unseen : ∀ n, ¬Seen s n := by
    rintro n ⟨r,read⟩
    rw [start.sites] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
  have unplaced : ∀ n, ¬Placed s n := by
    rintro n ⟨l',mem,hit⟩
    rcases cases' l' mem with rfl | read | read
    · simp [none] at hit
    · cases Option.some.inj (top.symm.trans read)
      simp [none] at hit
    cases Option.some.inj (module.symm.trans read)
    simp [none] at hit
  have taken : ∀ i : graph.Instance, hasParent s i → i = p.owner ∨ i = p.math := by
    rintro i ⟨l',read,seen⟩
    by_contra h
    obtain ⟨one,two⟩ := not_or.mp h
    cases other i l' read one two
    exact seen unset
  refine ⟨fun l' mem e eq => ?_,fun l' mem gone => ?_,fun i seen => ?_,fun l' mem i eq => ?_,
    ⟨1,tower⟩,fun i seen => .inr (taken i seen),fun i eq => .inr (.inr (.inr (root i eq))),
    fun i l' read one two filled => ?_,fun n seen => (unseen n seen).elim,
    fun n hit => (unplaced n hit).elim,fun i l' read one two r hit => ?_,
    fun n _ _ _ _ seen => (unseen n seen).elim⟩
  · rcases cases' l' mem with rfl | read | read
    · rw [unset] at eq
      cases eq
    · cases Option.some.inj (top.symm.trans read)
      cases eq
      trivial
    cases Option.some.inj (module.symm.trans read)
    cases eq
    trivial
  · rcases cases' l' mem with rfl | read | read
    · exact ⟨free,blank⟩
    · cases Option.some.inj (top.symm.trans read)
      cases gone
    cases Option.some.inj (module.symm.trans read)
    cases gone
  · rcases taken i seen with rfl | rfl
    · exact ⟨1,tower⟩
    exact ⟨2,.up module (by unfold Above; rfl) tower⟩
  · rcases cases' l' mem with rfl | read | read
    · rw [free] at eq
      cases eq
    · cases Option.some.inj (top.symm.trans read)
      cases eq
    cases Option.some.inj (module.symm.trans read)
    cases eq
    rw [size]
    exact bound
  · cases other i l' read one two
    exact (filled blank).elim
  cases other i l' read one two
  simp [blank] at hit

/-- What the finished scope builder leaves for every later stage. -/
structure Built (g : graph.Graph) (bodies : graph.Instance → Prop) (s : scope.Scopes) :
    Prop where
  seats : ∀ l ∈ s.levels.val, ∀ e, l.ingress = some e → Seat g e
  upward : ∀ i : graph.Instance, i.val < s.levels.val.length → ∃ k, Upward s k (some i)
  parents : ∀ l ∈ s.levels.val, ∀ i : graph.Instance, l.parent = some i →
    i.val < s.levels.val.length
  owned : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.written.val ≠ [] →
    bodies i ∧ Ownership.Written g i l.written.val ∧ l.ingress ≠ none
  seen : ∀ n, Placed s n ↔ Seen s n
  rows : ∀ l ∈ s.levels.val, ∀ r ∈ l.written.val, Placed s r.value
  parts : ∀ (n : graph.Node) e es, Placed s n → g.nodes.val[n.val]? = some e →
    children g e.term = some es → ∀ x ∈ es, Placed s x.1

/-- Later stages keep the place, the rows and the expressions of every level. -/
private structure Kin (s t : scope.Scopes) : Prop where
  size : t.levels.val.length = s.levels.val.length
  level : ∀ (i : Nat) l u, s.levels.val[i]? = some l → t.levels.val[i]? = some u →
    u.parent = l.parent ∧ u.ingress = l.ingress ∧ u.written = l.written ∧
      u.occurrences = l.occurrences
  sites : t.sites = s.sites

private theorem Kin.of {R : scope.Level → scope.Level → Prop}
    (pairs : List.Forall₂ R s.levels.val t.levels.val)
    (same : ∀ l u, R l u → u.parent = l.parent ∧ u.ingress = l.ingress ∧ u.written = l.written ∧
      u.occurrences = l.occurrences) (sites : t.sites = s.sites) : Kin s t := by
  refine ⟨pairs.length_eq.symm,fun i l u one two => ?_,sites⟩
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨high,rfl⟩ := List.getElem?_eq_some_iff.mp two
  exact same _ _ (pairs.get low high)

private theorem Kin.old (kin : Kin s t) {i : Nat} {u} (read : t.levels.val[i]? = some u) :
    ∃ l, s.levels.val[i]? = some l ∧ u.parent = l.parent ∧ u.ingress = l.ingress ∧
      u.written = l.written ∧ u.occurrences = l.occurrences := by
  have low : i < s.levels.val.length := kin.size ▸ (List.getElem?_eq_some_iff.mp read).choose
  exact ⟨_,List.getElem?_eq_getElem low,kin.level i _ u (List.getElem?_eq_getElem low) read⟩

private theorem Kin.new (kin : Kin s t) {i : Nat} {l} (read : s.levels.val[i]? = some l) :
    ∃ u, t.levels.val[i]? = some u ∧ u.parent = l.parent ∧ u.ingress = l.ingress ∧
      u.written = l.written ∧ u.occurrences = l.occurrences := by
  have low : i < t.levels.val.length := kin.size.symm ▸ (List.getElem?_eq_some_iff.mp read).choose
  exact ⟨_,List.getElem?_eq_getElem low,kin.level i l _ read (List.getElem?_eq_getElem low)⟩

private theorem Kin.placed (kin : Kin s t) (n : graph.Node) : Placed t n ↔ Placed s n := by
  constructor
  · rintro ⟨u,mem,hit⟩
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨l,old,_,_,_,same⟩ := kin.old read
    exact ⟨l,List.mem_of_getElem? old,same ▸ hit⟩
  rintro ⟨l,mem,hit⟩
  obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨u,new,_,_,_,same⟩ := kin.new read
  exact ⟨u,List.mem_of_getElem? new,same ▸ hit⟩

private theorem Kin.upward (kin : Kin s t) {k o} (h : Upward s k o) : Upward t k o := by
  induction h with
  | top => exact .top _
  | @up k i l read _ ih =>
    obtain ⟨u,new,parent,ingress,_,_⟩ := kin.new read
    refine .up new ?_
    have : onward t u = onward s l := by
      unfold onward
      rw [ingress,parent,kin.sites]
    rwa [this]

private theorem Built.kin (old : Built g bodies s) (kin : Kin s t) : Built g bodies t := by
  have back : ∀ u ∈ t.levels.val, ∃ l ∈ s.levels.val, u.parent = l.parent ∧
      u.ingress = l.ingress ∧ u.written = l.written := by
    intro u mem
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨l,was,one,two,three,_⟩ := kin.old read
    exact ⟨l,List.mem_of_getElem? was,one,two,three⟩
  refine ⟨fun u mem e eq => ?_,fun i low => ?_,fun u mem i eq => ?_,fun i u read filled => ?_,
    fun n => ?_,fun u mem r hit => ?_,fun n e es hit read order x mem => ?_⟩
  · obtain ⟨l,was,_,two,_⟩ := back u mem
    exact old.seats l was e (two ▸ eq)
  · obtain ⟨k,up⟩ := old.upward i (kin.size ▸ low)
    exact ⟨k,kin.upward up⟩
  · obtain ⟨l,was,one,_⟩ := back u mem
    rw [kin.size]
    exact old.parents l was i (one ▸ eq)
  · obtain ⟨l,was,_,two,three,_⟩ := kin.old read
    rw [two]
    rw [three] at filled ⊢
    exact old.owned i l was filled
  · rw [kin.placed,old.seen]
    unfold Seen
    rw [kin.sites]
  · obtain ⟨l,was,_,_,three⟩ := back u mem
    exact (kin.placed _).mpr (old.rows l was r (three ▸ hit))
  exact (kin.placed _).mpr (old.parts n e es ((kin.placed n).mp hit) read order x mem)

private theorem finished {entry} (part : Sole g bodies nodes side up write) (shape : Shape g)
    (root : ∀ i, entry = some i → bodies i ∧ i ≠ p.owner ∧ i ≠ p.math)
    (built : scope.build g p entry = .ok s)
    (source : Completion.ScopeOrigins g p entry s) :
    Built g bodies s ∧ ∀ i, entry = some i → i ∈ s.order.val := by
  obtain ⟨base,math,first,last,outer,start,_,_,_,history,_,_,_,_,sites,order,_,flags⟩ := source
  have done : Walk g p entry bodies last [] := by
    cases entry with
    | none =>
      change last = first at history
      rw [history]
      exact begun outer start fun i eq => by cases eq
    | some i =>
      obtain ⟨a,_,path⟩ := history
      have before : Walk g p (some i) bodies first (firstTask p i a) :=
        begun outer start fun j eq => by
          cases eq
          exact ⟨_,List.mem_singleton_self _,rfl⟩
      refine (trace part shape before ?_ path).1
      intro y hit
      cases List.mem_singleton.mp hit
      exact ⟨(root i rfl).1,trivial,before.outer,fun n eq => by cases eq⟩
  have kin : Kin last s := .of flags (fun l u eq => by rw [eq]; exact ⟨rfl,rfl,rfl,rfl⟩) sites
  have quiet : ∀ (i : graph.Instance) l, last.levels.val[i.val]? = some l → l.written.val ≠ [] →
      i ≠ p.owner ∧ i ≠ p.math := by
    intro i l read filled
    by_contra h
    have native : i = p.owner ∨ i = p.math := by
      by_cases one : i = p.owner
      · exact .inl one
      by_cases two : i = p.math
      · exact .inr two
      exact (h ⟨one,two⟩).elim
    obtain ⟨u,now,nil⟩ := quiet_levels outer built i native
    obtain ⟨l',was,_,_,same,_⟩ := kin.old now
    cases Option.some.inj (read.symm.trans was)
    exact filled (by rw [← same]; exact nil)
  have sound : Built g bodies last := by
    refine ⟨done.seats,fun i low => ?_,done.parents,fun i l read filled => ?_,
      fun n => ⟨done.back n,done.placed n⟩,fun l mem r hit => ?_,
      fun n e es hit read order x mem => ?_⟩
    · have read := List.getElem?_eq_getElem low
      by_cases seen : last.levels.val[i.val].ingress = none
      · obtain ⟨up,_⟩ := done.idle _ (List.getElem_mem low) seen
        refine ⟨1,.up read ?_⟩
        have : onward last last.levels.val[i.val] = none := by
          unfold onward
          rw [seen]
          exact up
        rw [this]
        exact .top 0
      obtain ⟨k,tower⟩ := done.entered i ⟨_,read,seen⟩
      exact ⟨k,tower.upward⟩
    · obtain ⟨one,two⟩ := quiet i l read filled
      obtain ⟨inside,rows⟩ := done.owned i l read one two filled
      refine ⟨inside,rows,fun blank => ?_⟩
      exact filled (done.idle l (List.mem_of_getElem? read) blank).2
    · obtain ⟨i,low,get⟩ := List.mem_iff_getElem.mp mem
      have cap := low.trans_le last.levels.property
      obtain ⟨i,rfl⟩ : ∃ w : graph.Instance, w.val = i := ⟨Usize.ofNatCore i (by
        simp [Usize.max,Usize.numBits] at cap ⊢
        omega),rfl⟩
      have read : last.levels.val[i.val]? = some l := by rw [List.getElem?_eq_getElem low,get]
      obtain ⟨one,two⟩ := quiet i l read (List.ne_nil_of_mem hit)
      rcases done.rows i l read one two r hit with seen | ⟨_,mem⟩
      · exact done.placed _ seen
      cases mem
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
    rcases done.parts n e es k x (done.back n hit) read order at_ with seen | ⟨_,mem⟩ | ⟨_,_,mem,_⟩
    · exact done.placed _ seen
    · cases mem
    cases mem
  refine ⟨sound.kin kin,fun i eq => ?_⟩
  obtain ⟨_,one,two⟩ := root i eq
  rw [order]
  rcases done.first i eq with h | h | h | ⟨_,mem,_⟩
  · exact h
  · exact (one h).elim
  · exact (two h).elim
  cases mem

theorem begin_fields {l : Loaded} {a : Analysis} {old root}
    (run : katlang_kernel.begin l = .ok (a,old,root)) : a.program = l.program ∧ a.root = l.root ∧
      a.prelude = l.prelude := by
  unfold katlang_kernel.begin at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,rfl,rfl⟩

private theorem tracked_kin (kept : Settlement.Tracks t s) : Kin s t := by
  have pairs : List.Forall₂ (fun old now => Settlement.position old = Settlement.position now)
      s.levels.val t.levels.val := by
    have := kept.levels.symm
    rw [← List.forall₂_eq_eq_eq,List.forall₂_map_left_iff,List.forall₂_map_right_iff] at this
    exact this
  refine .of pairs (fun l u eq => ?_) kept.sites
  cases l
  cases u
  cases eq
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The scopes after the settlement keep everything that the builder recorded. Each loaded
expression has one holder, and every level with rows lies in that part. -/
theorem settled_built {l : Loaded} {a : Analysis} {s f k m} (state : Schedule.Settled l a s f k m) :
    ∃ bodies nodes side up write, Sole a.program bodies nodes side up write ∧
      Built a.program bodies s ∧ ∀ i, a.root = some i → i ∈ s.order.val := by
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  obtain ⟨bodies,nodes,side,up,write,part,rooted⟩ := input_sole actions input
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,built⟩ := SourceScheduledSettlement.opened start
  obtain ⟨_,entry,_⟩ := begin_fields start
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,load,image,edges,entered⟩ := input
  obtain ⟨_,direct⟩ := _root_.RustM4.Configured.SourceScheduledTables.acquired_names load
  have shape : Shape l.program :=
    ⟨(image.reserved read ParserRoom.Meter.parser_storage).rows,direct⟩
  have kept := Settlement.tracks run
  obtain ⟨done,head⟩ := finished part shape (fun i eq => by
    obtain ⟨low,more,_⟩ := image.position read eq
    refine ⟨rooted i eq,fun h => ?_,fun h => ?_⟩
    · rw [h] at low
      omega
    rw [h] at low
    omega) built first.owners
  rw [same,entry,kept.order]
  exact ⟨bodies,nodes,side,up,write,part,done.kin (tracked_kin kept),head⟩

end RustM4.Configured.SourceSettling
