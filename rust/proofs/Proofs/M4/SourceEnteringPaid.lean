import Proofs.M4.SourceEnteringCatalog
import Proofs.M4.SourceEnteringFallbacks
import Proofs.M4.SourceEnteringTables
import Proofs.M4.SourceLocatingArea
import Proofs.M4.SourceArmRoute
import Proofs.M4.SourceRequestedCopy

/-! The copy of a clause that can be selected is paid for. The scope builder
entered the clause, so the clause lies in the part of the loaded program in
which every expression has one holder. Everything in that part together pays for
a copy, and an accepted program leaves far more room. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Ownership Clauses Clauses.CopyWalk
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open SourceSettling (Sole)
open SourceScheduledResolution (Homed)
open SourceRecording (passed)

/-- The lists of an accepted program leave room for one copy of a clause and for all modules. -/
def Roomy : Prop := ∀ t cap profile ops policy table l b, CallerTables.Fits ops (some table) →
  ¬Loading.Over t (some table) → parser.parse t cap profile = .ok b.document →
    acquire t b.document profile ops policy (some table) = .ok l → passes l = .ok b → Eligible b →
      SourceImage.Imported.Capacity b.program 3758096384

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}

/-- A clause that has a place was entered in order. -/
private def Ranked (s : scope.Scopes) : Prop :=
  ∀ (i : graph.Instance) l f k, s.levels.val[i.val]? = some l → l.ingress = some (.Arm f k) →
    i ∈ s.order.val

private theorem Ranked.initial {base math} (start : Initial s g p base math) : Ranked s := by
  obtain ⟨l,u,v,_,_,off,_,_,levels⟩ := start.levels
  intro i x f k read arm
  rw [levels] at read
  by_cases two : p.math.val = i.val
  · cases UScalar.eq_of_val_eq two
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.getElem?_set_self (by simpa using low)] at read
    cases Option.some.inj read
    cases arm
  rw [List.getElem?_set_ne two] at read
  by_cases one : p.owner.val = i.val
  · cases UScalar.eq_of_val_eq one
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.getElem?_set_self (by simpa using low)] at read
    cases Option.some.inj read
    cases arm
  rw [List.getElem?_set_ne one] at read
  cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
  cases off.symm.trans arm

private theorem Ranked.walk {xs ts} (start : Ranked s) (path : Prefix g p s xs t ts) :
    Ranked t := by
  induction path with
  | refl => exact start
  | @next t u x ts us _ event ih =>
    cases event with
    | shared | present | last | child => exact ih
    | @openLevel e a l outer _ jobs slot _ registered =>
      obtain ⟨v,w,cs,_,_,levels,_,_⟩ := registered.placed
      intro i x f k read arm
      rw [registered.order]
      rw [levels] at read
      by_cases two : (container t e).val = i.val
      · cases UScalar.eq_of_val_eq two
        have low := (List.getElem?_eq_some_iff.mp read).choose
        rw [List.getElem?_set_self (by simpa using low)] at read
        cases Option.some.inj read
        exact List.mem_append_left _ (ih _ outer f k slot.ancestor arm)
      rw [List.getElem?_set_ne two] at read
      by_cases one : e.body.val = i.val
      · cases UScalar.eq_of_val_eq one
        exact List.mem_append_right _ List.mem_cons_self
      rw [List.getElem?_set_ne one] at read
      exact List.mem_append_left _ (ih i x f k read arm)
    | @occurrence n e l r _ next _ _ here _ record =>
      obtain ⟨v,_,levels⟩ := record.levels
      intro i x f k read arm
      rw [record.order]
      rw [levels] at read
      by_cases same : r.owner.val = i.val
      · cases UScalar.eq_of_val_eq same
        have low := (List.getElem?_eq_some_iff.mp read).choose
        rw [List.getElem?_set_self (by simpa using low)] at read
        cases Option.some.inj read
        exact ih _ l f k here arm
      rw [List.getElem?_set_ne same] at read
      exact ih i x f k read arm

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

private theorem ranked {root} (origin : Completion.ScopeOrigins g p root s) : Ranked s := by
  obtain ⟨_,_,u,t,_,start,_,_,_,history,_,_,_,_,_,order,_,flags⟩ := origin
  have last : Ranked t := by
    cases root with
    | none =>
      change t = u at history
      rw [history]
      exact .initial start
    | some i =>
      obtain ⟨_,_,path⟩ := history
      exact Ranked.walk (.initial start) path
  intro i x f k read arm
  obtain ⟨y,old,same⟩ := paired flags _ _ read
  rw [order]
  rw [same] at arm
  exact last i y f k old arm

/-- Both parts of the program together are closed under the scope builder. -/
private theorem shared {one two : graph.Instance → Prop} {here there side : graph.Node → Prop}
    {home : graph.Node → Option graph.Instance} {up : graph.Node → Option SourceImage.Discovery.Job}
    {write : graph.Instance → Option graph.Member}
    (homes : Homed g one here home) (sole : Sole g two there side up write) :
    SourceLocating.Area g (fun i => one i ∧ two i) (fun n => here n ∧ (there n ∨ side n))
      fun _ => True := by
  constructor
  · rintro i ⟨left,right⟩
    obtain ⟨a,read,stead⟩ := homes.body i left
    obtain ⟨_,again,rooted⟩ := sole.body i right
    cases Option.some.inj (read.symm.trans again)
    refine ⟨a,read,?_,?_,fun kind x hit => ⟨stead.arms kind x hit,rooted.arms kind x hit⟩,
      fun m hit => ?_⟩
    · obtain ⟨v,at_,_,blank,all⟩ := stead.opens
      obtain ⟨_,same,more⟩ := rooted.opens
      cases Option.some.inj (at_.symm.trans same)
      exact ⟨v,at_,blank,fun n hit => ⟨(all n hit).1,.inl (more n hit)⟩⟩
    · obtain ⟨v,at_,all⟩ := stead.output
      obtain ⟨_,same,_,more⟩ := rooted.output
      cases Option.some.inj (at_.symm.trans same)
      exact ⟨v,at_,fun n hit => ⟨⟨(all n hit).1,.inl (more n hit).1⟩,trivial⟩⟩
    have kind : a.kind ≠ .Family := fun kind => by
      rw [rooted.family kind] at hit
      cases hit
    obtain ⟨p,at_,inside⟩ := stead.members kind m hit
    obtain ⟨_,same,more,_⟩ := rooted.members m hit
    cases Option.some.inj (at_.symm.trans same)
    exact ⟨p,at_,inside,more⟩
  rintro n ⟨left,right⟩
  obtain ⟨e,xs,read,parts,all,blocks⟩ := homes.node n left
  refine ⟨e,xs,read,parts,fun x hit => ⟨(all x hit).1,?_⟩,fun i form => ⟨blocks i form,?_⟩⟩
  · rcases right with real | aside
    · obtain ⟨_,_,again,same,_,each,_⟩ := sole.node n real
      cases Option.some.inj (read.symm.trans again)
      cases Option.some.inj (parts.symm.trans same)
      by_cases fall : x.2 = .inr .Fallback
      · exact .inr ((each x hit).1 fall)
      exact .inl ((each x hit).2 fall).1
    obtain ⟨_,again,shape⟩ := sole.side n aside
    cases Option.some.inj (read.symm.trans again)
    rcases shape with ⟨k,form⟩ | ⟨o,l,r,form,deeper⟩ <;> rw [form] at parts <;>
      cases Option.some.inj parts
    · cases hit
    cases List.mem_singleton.mp hit
    exact .inr deeper
  rcases right with real | aside
  · obtain ⟨_,_,again,_,_,_,more⟩ := sole.node n real
    cases Option.some.inj (read.symm.trans again)
    exact more i form
  obtain ⟨_,again,shape⟩ := sole.side n aside
  cases Option.some.inj (read.symm.trans again)
  rcases shape with ⟨k,other⟩ | ⟨o,l,r,other,_⟩ <;> cases form.symm.trans other

/-- The regions of single holders contain every clause that the first pass entered. -/
private theorem entered_regions {l : Loaded} {b : Analysis} {start : scope.Scopes}
    (input : Schedule.Input l) (pass : passes l = .ok b) (yes : Eligible b)
    (built : scope.build l.program l.prelude l.root = .ok start) :
    ∃ one here home two there side up write, Homed l.program one here home ∧
      Sole l.program two there side up write ∧
      ∀ (i : graph.Instance) x f k, start.levels.val[i.val]? = some x →
        x.ingress = some (.Arm f k) → one i ∧ two i := by
  have actions := ParserJobs.source_parser_actions
  have shape := SourceScheduledResolution.shape_of_names SourceScheduledResolution.open_names
  obtain ⟨one,here,home,homes,first⟩ := SourceScheduledResolution.input_homed actions shape input
  obtain ⟨two,there,side,up,write,sole,second⟩ := SourceSettling.input_sole actions input
  refine ⟨one,here,home,two,there,side,up,write,homes,sole,fun i x f k read arm => ?_⟩
  obtain ⟨y,r,_,P⟩ := passed actions input pass yes
  obtain ⟨old,begun⟩ := P.start
  obtain ⟨_,_,_,_,_,again,_,_,empty,_⟩ := Access.inspected pass
  cases Result.ok_injective (begun.symm.trans again)
  have full : r.rewrites.complete = true := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := P.trace.stages
    rw [eq]
  obtain ⟨_,layers,meter,_,_,_,_,_,settle,_⟩ :=
    Applied.rewrite_route P.run (Applied.initial_selection empty) full P.trace.clear
  obtain ⟨same,_,made⟩ := SourceScheduledSettlement.opened begun
  cases Result.ok_injective (built.symm.trans made)
  obtain ⟨_,_,call,look,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans begun)
  have state : Schedule.Settled l y r.scopes r.facts layers meter := ⟨input,⟨old,begun⟩,settle⟩
  obtain ⟨_,entry,_⟩ := SourceSettling.begin_fields begun
  have area := shared homes sole
  rw [← same] at area
  have inside := SourceLocating.settled_within state area fun j eq =>
    ⟨first j (entry.symm.trans eq),second j (entry.symm.trans eq)⟩
  refine inside.bodies i ?_
  rw [(Settlement.tracks settle).order]
  exact ranked look.owners i x f k read arm

/-- An admission adds one expression to a program with enough room. -/
theorem admitted_room {g h : graph.Graph} {root v} {n : Nat}
    (cap : SourceImage.Imported.Capacity g (n+1))
    (check : admission.check_root g root = .ok (v,h)) :
    Lowering.Space h n ∧ h.links.val.length + n ≤ Usize.max := by
  obtain ⟨push,shape,_⟩ := Access.admission_gate check
  obtain ⟨words,nodes,rows,patterns,members,bodies,ids⟩ := cap.graph.space
  have links := cap.links
  have size := congrArg List.length push
  rw [List.length_append,List.length_singleton] at size
  rw [shape]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> dsimp only <;> omega

/-- One catalog of the whole loaded program serves each clause that can be selected. An accepted
program is small, so the catalog has few records. This needs no room in the lists. -/
theorem request_catalog {t cap profile ops policy table} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some .Admitted) {i r} (arm : EnteredArm a i r) {l : Loaded}
    (load : acquire t a.document profile ops policy (some table) = .ok l) :
    ∃ c : Catalog l.program (alloc.vec.Vec.deref a.deferred.text), i ∈ c.domain ∧
      c.space ≤ 201326592 := by
  have read := (Route.entry call legal).1
  obtain ⟨_,_,u,b,_,_,_,again,pass,ok,pub,root,_⟩ := Access.source_entry call verdict
  cases Result.ok_injective (again.symm.trans load)
  have same : b.document = a.document := by
    obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
    rw [eq]
  rw [← same] at read load
  have input := passes_input fit legal read load pass ok
  obtain ⟨_,start,load',built,_,_,x,f,k,level,ingress⟩ := request_source call verdict arm
  rw [← same] at load'
  cases Result.ok_injective (load'.symm.trans load)
  obtain ⟨one,here,home,two,there,side,up,write,homes,sole,inside⟩ :=
    entered_regions input pass ok built
  obtain ⟨_,load'',saved,_⟩ := Headers.entered call verdict arm
  rw [← same] at load''
  cases Result.ok_injective (load''.symm.trans load)
  obtain ⟨c,held,price⟩ := region_catalog saved
    (source_request_fallbacks _ _ _ _ _ _ _ _ fit legal read load)
    (own_arms_lasting.loaded fit legal read load) homes sole
  obtain ⟨left,right⟩ := inside i x f k level ingress
  refine ⟨c,held i left right,?_⟩
  obtain ⟨_,_,count,_⟩ := Schedule.initial_counts ParserJobs.source_parser_actions input
  obtain ⟨total,_⟩ := Schedule.census ParserJobs.source_parser_actions input
    (Access.Placement.Stable.refl _)
  have branches := SourceScheduledChecks.few_arms input (Access.Placement.Stable.refl _)
  unfold HostRules.nodeUnits at count
  rw [Admit.Walk.total,List.length_flatMap] at total
  rw [total] at price
  omega

/-- An accepted program leaves room for all modules, whatever clause is selected. -/
theorem request_room (room : Roomy) {t cap profile ops policy table}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (verdict : a.admission = some .Admitted) :
    Lowering.Space a.program 3758096383 ∧ a.program.links.val.length + 3758096383 ≤ Usize.max := by
  have read := (Route.entry call legal).1
  obtain ⟨_,_,l,b,_,_,_,load,pass,ok,pub,root,_,_,_,check⟩ := Access.source_entry call verdict
  have same : b.document = a.document := by
    obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
    rw [eq]
  rw [← same] at read load
  exact admitted_room (room _ _ _ _ _ _ _ _ fit legal read load pass ok) check

/-- The copy of a clause that can be selected is paid for. The bodies and expressions that can
pay are those of the whole loaded program, so a module that is used twice is counted once. -/
theorem source_request_paid (room : Roomy) : ∀ t cap profile ops policy table,
    CallerTables.Fits ops (some table) → ¬Loading.Over t (some table) → ∀ a,
      with_modules t cap profile ops policy (some table) = .ok a →
      a.document.root ≠ none → a.admission = some .Admitted → a.modules.published = true →
      Admissible a → ∀ i r, EnteredArm a i r → r.item.body = i → r.item.refused = none →
        ∀ l, acquire t a.document profile ops policy (some table) = .ok l →
          ∀ v, l.program.bodies.val[i.val]? = some v → v.pending = true →
            ∃ c : Catalog l.program (alloc.vec.Vec.deref a.deferred.text), i ∈ c.domain ∧
              CopyWalk.Room a.program c.space := by
  intro t cap profile ops policy table fit legal a call _ verdict _ _ i r arm _ _ l load _ _ _
  obtain ⟨c,held,small⟩ := request_catalog fit legal call verdict arm load
  obtain ⟨⟨_,nodes,rows,_,members,bodies,_⟩,links⟩ := request_room room fit legal call verdict
  exact ⟨c,held,by omega,by omega,by omega,by omega,by omega,by omega⟩

end RustM4.Configured.SourceEntering
