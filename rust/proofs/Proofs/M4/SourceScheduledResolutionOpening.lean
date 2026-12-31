import Proofs.M4.SourceScheduledResolutionLook
import Proofs.M4.SourceScheduledResolutionOwners
import Proofs.M4.FlagRoutes

/-! What the scope builder hands to the last pass of a settlement. A level
with written rows was entered in order, or it belongs to one of the two
native namespaces, which declare members of their own. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel RustM2 Ownership Structural SourceScheduledTables SourceScheduledSettlement
open SourceImage SourceAdmission.SourceBranches Lookup

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes} {d : Diagram}

/-- Where the rows of a level come from. -/
private def Entered (p : prelude.Prelude) (s : scope.Scopes) : Prop :=
  ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.written.val ≠ [] →
    i ∈ s.order.val ∨ (l.ingress = some .Prelude ∧ i = p.owner) ∨ (l.ingress = some .Math ∧ i = p.math)

private theorem Entered.initial {base math} (start : Initial s g p base math) : Entered p s := by
  obtain ⟨l,u,v,blank,_,_,_,_,levels⟩ := start.levels
  intro i x read rows
  rw [levels] at read
  by_cases two : p.math.val = i.val
  · cases UScalar.eq_of_val_eq two
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.getElem?_set_self (by simpa using low)] at read
    cases Option.some.inj read
    exact .inr (.inr ⟨rfl,rfl⟩)
  rw [List.getElem?_set_ne two] at read
  by_cases one : p.owner.val = i.val
  · cases UScalar.eq_of_val_eq one
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.getElem?_set_self (by simpa using low)] at read
    cases Option.some.inj read
    exact .inr (.inl ⟨rfl,rfl⟩)
  rw [List.getElem?_set_ne one] at read
  cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
  exact (rows blank).elim

private theorem Entered.walk {xs ts} (start : Entered p s) (path : Prefix g p s xs t ts) :
    Entered p t := by
  induction path with
  | refl => exact start
  | @next t u x ts us _ event ih =>
    cases event with
    | shared | present | last | child => exact ih
    | @openLevel e a l outer _ jobs slot _ registered =>
      obtain ⟨v,w,cs,_,_,levels,_,_⟩ := registered.placed
      intro i x read rows
      rw [registered.order]
      rw [levels] at read
      by_cases two : (container t e).val = i.val
      · cases UScalar.eq_of_val_eq two
        have low := (List.getElem?_eq_some_iff.mp read).choose
        rw [List.getElem?_set_self (by simpa using low)] at read
        cases Option.some.inj read
        rcases ih _ outer slot.ancestor rows with old | native
        · exact .inl (List.mem_append_left _ old)
        · exact .inr native
      rw [List.getElem?_set_ne two] at read
      by_cases one : e.body.val = i.val
      · cases UScalar.eq_of_val_eq one
        exact .inl (List.mem_append_right _ List.mem_cons_self)
      rw [List.getElem?_set_ne one] at read
      rcases ih i x read rows with old | native
      · exact .inl (List.mem_append_left _ old)
      · exact .inr native
    | @occurrence n e l r _ next _ _ here _ record =>
      obtain ⟨v,_,levels⟩ := record.levels
      intro i x read rows
      rw [record.order]
      rw [levels] at read
      by_cases same : r.owner.val = i.val
      · cases UScalar.eq_of_val_eq same
        have low := (List.getElem?_eq_some_iff.mp read).choose
        rw [List.getElem?_set_self (by simpa using low)] at read
        cases Option.some.inj read
        exact ih _ l here rows
      rw [List.getElem?_set_ne same] at read
      exact ih i x read rows

private theorem paired {α β : Type} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys) :
    ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y := by
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro i x read
    cases i with
    | zero =>
      cases Option.some.inj read
      exact ⟨_,rfl,head⟩
    | succ i => exact ih i x read

private theorem entered {root} (origin : Completion.ScopeOrigins g p root s) : Entered p s := by
  obtain ⟨_,_,u,t,_,start,_,_,_,history,_,_,_,_,_,order,_,flags⟩ := origin
  have last : Entered p t := by
    cases root with
    | none =>
      change t = u at history
      rw [history]
      exact .initial start
    | some i =>
      obtain ⟨_,_,path⟩ := history
      exact Entered.walk (.initial start) path
  intro i x read rows
  obtain ⟨y,old,same⟩ := paired flags _ _ read
  rw [order]
  rw [same] at rows ⊢
  exact last i y old rows

private theorem deepened (shape : Shape g)
    (outside : ∀ b, g.bodies.val[p.owner.val]? = some b ∨ g.bodies.val[p.math.val]? = some b →
      b.kind ≠ .Inferred) {entry} (source : Completion.ScopeOrigins g p entry s)
    (form : Layout g .Source d) (walk : ∀ i, entry = some i → Under d 300 (.Body i))
    (named : Named g) (routes : FixedMiss.Routes g s) (edges : Edges g) : Deep g s := by
  obtain ⟨last,track,sites,_,flags⟩ := tracked shape outside source form walk
  have follow {n : graph.Node} (h : Under d 300 (.Expr n)) : Whole g n :=
    under_whole form named (by omega) h
  refine ⟨?_,?_,?_,edges.properties⟩
  · intro l mem n hit
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨old,was,_,_,_,uses⟩ := paired flags i l read
    exact follow (track.uses old (List.mem_of_getElem? was) n (uses ▸ hit))
  · intro n r m read above
    rw [sites] at read
    cases (track.sites n r read).1 with
    | top known free =>
      cases Option.some.inj (Option.some.inj (read.symm.trans known))
      rw [free] at above
      cases above
    | up known up rest =>
      cases Option.some.inj (Option.some.inj (read.symm.trans known))
      cases Option.some.inj (above.symm.trans up)
      cases rest with
      | top known _ => exact follow (track.sites m _ known).2
      | up known _ _ => exact follow (track.sites m _ known).2
  · intro l hit m way
    have route := routes.entries l hit
    rw [way] at route
    obtain ⟨_,stored,_⟩ := route
    exact (List.getElem?_eq_some_iff.mp stored).choose

/-- What an admitted opening offers to the passes after the solver. -/
theorem opening_deep (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    Deep a.program a.scopes ∧ Stored a.program a.scopes l.prelude := by
  have ground := (entry_ground actions input start
    (SourceReachedSettlement.input_reads input)).1
  have reads := SourceReachedSettlement.input_reads input
  have owned := input_owned actions input
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,built⟩ := opened start
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,edges,entered'⟩ := input
  rw [same] at ground ⊢
  obtain ⟨_,direct⟩ := acquired_names run
  obtain ⟨listed,_⟩ := PropertyOwners.acquisition_positions run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨⟨_,_,load⟩,_⟩,_,pairs,_,⟨_,_,top,kind,_,_,_,_,declared,_⟩,
    ⟨_,_,group,other,_,_,_,_,named,_⟩,_⟩ := Idle.acquired_catalogue image
  have shape : Shape l.program :=
    ⟨(image.reserved read ParserRoom.Meter.parser_storage).rows,direct⟩
  have outside : ∀ b, l.program.bodies.val[l.prelude.owner.val]? = some b ∨
      l.program.bodies.val[l.prelude.math.val]? = some b → b.kind ≠ .Inferred := by
    rintro b (hit | hit)
    · cases Option.some.inj (top.symm.trans hit)
      simp [kind]
    cases Option.some.inj (group.symm.trans hit)
    simp [other]
  have enter : l.root = some i := by
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
    exact same.trans root
  obtain ⟨_,check,_,views⟩ := first_walk read image edges
  cases Result.ok_injective (check.symm.trans entered'.2.2)
  obtain ⟨view,form,all,below,_⟩ := views i enter
  have held {x : Part} : x ∈ view.nodes ↔ Host.Storage.InRange l.program x := by
    rw [all]
    exact Host.Storage.within ..
  refine ⟨deepened shape outside first.owners form ?_ (reads.named edges)
    (FixedMiss.Routes.origins listed first.owners) edges,edges,owned,
    (List.getElem?_eq_some_iff.mp load).choose,?_⟩
  · intro j hit
    cases Option.some.inj (enter.symm.trans hit)
    obtain ⟨_,_,_,stored⟩ := image.position read enter
    exact ⟨held.mpr (List.getElem?_eq_some_iff.mp stored).choose,below.mp rfl⟩
  · intro j x hit ok r mem
    rcases entered first.owners j x hit (List.ne_nil_of_mem mem) with ordered | ⟨way,rfl⟩ | ⟨way,rfl⟩
    · exact ground.written j ordered x hit r mem
    · rcases ok with ⟨m,other⟩ | empty
      · rw [way] at other
        cases other
      · have := declared.symm.trans (empty _ top)
        simp at this
    · rcases ok with ⟨m,other⟩ | empty
      · rw [way] at other
        cases other
      · have none := named.symm.trans (empty _ group)
        have size := pairs.length_eq
        rw [List.map_eq_nil_iff.mp none] at size
        cases size

end RustM4.Configured.SourceScheduledResolution
