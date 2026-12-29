import Relations.M4.FixedMiss
import Proofs.M4.NoticeOrder
import Proofs.M4.PromotionIndex
import Proofs.M4.RoleAt
import Proofs.M4.AssignmentRows
import Proofs.M4.Transport

/-! The two gates of the written miss check and their composition at
a direct input receiver. The same proof covers both Grace positions
and a bare name. It starts with the stored graph and detection facts. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel «structure» RustM2
open scoped Classical

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {m : graph.Member}
variable {p : graph.Property} {site : graph.Instance} {clear : Bool}

/-- All routes and resolutions, including an edge that a later pass
could confirm. Only a certain extension with a lexical error qualifies. -/
theorem question (r : Route) (b : Resolution) (directive : graph.Member) :
    deferred.receiver_question r b directive =
      .ok (if Certain r b directive then .ClosedMiss else .Receiver) := by
  cases r with
  | Extension gap =>
    cases gap <;> cases b <;> simp [deferred.receiver_question,Certain]
    split <;> rfl
  | _ => simp [deferred.receiver_question,Certain]

theorem own_calculation (id : graph.Instance) (a : Summary) :
    deferred.own_calculation id a = .ok (decide (Own id a)) := by
  cases link : a.link <;> cases view : a.surface <;>
    simp [deferred.own_calculation,Own,link,view] <;> split_ifs <;> simp_all

theorem own_input (id : graph.Instance) (a : Summary) :
    deferred.input_receiver id a (.Parameter id) =
      .ok (some (if Own id a then .Own else .Undecided)) := by
  by_cases ok : Own id a <;> simp [deferred.input_receiver,own_calculation,ok]

theorem other_head (id : graph.Instance) (a : Summary) (h : Resolution)
    (other : h ≠ .Parameter id) : deferred.input_receiver id a h = .ok none := by
  cases h <;> simp_all [deferred.input_receiver]

/-- Only the summary's own inputs and namespace matter on a path
whose head names a different declaration. A miss can contribute
an input even though the head contributes none. -/
theorem calculation_receiver (id : graph.Instance) (a : Summary) (head : Resolution) :
    deferred.calculation_receiver id a head =
      .ok (if Own id a then some .Own else
        if head = .Parameter id then some .Undecided else none) := by
  by_cases own : head = .Parameter id
  · subst head
    by_cases ok : Own id a <;> simp [deferred.calculation_receiver,own_input,ok]
  by_cases ok : Own id a <;>
    simp [deferred.calculation_receiver,other_head id a head own,own,own_calculation,ok]

theorem Consulted.run {i through} (chain : Consulted s through i clear) :
    scope.deferred.Scopes.fixed_opened_loop i s through = .ok clear := by
  induction chain with
  | endAt => rw [scope.deferred.Scopes.fixed_opened_loop]
  | outside get stop =>
    rw [scope.deferred.Scopes.fixed_opened_loop]
    simp [scope.Scopes.level,fetch,get,stop]
  | waiting get inside blocked =>
    rw [scope.deferred.Scopes.fixed_opened_loop]
    simp [scope.Scopes.level,fetch,get,inside,blocked]
  | deciding get inside known stop =>
    rw [scope.deferred.Scopes.fixed_opened_loop]
    simp [scope.Scopes.level,fetch,get,inside,known,stop]
  | @enclosing i l _ get inside known different _ ih =>
    rw [scope.deferred.Scopes.fixed_opened_loop]
    cases through with
    | none => simp [scope.Scopes.level,fetch,get,inside,known,ih]
    | some j =>
      have diff : i ≠ j := by intro h; exact different (congrArg some h.symm)
      simp [scope.Scopes.level,fetch,get,inside,known,diff,ih]

theorem Opens.run {i} (chain : Opens s i clear) :
    scope.deferred.Scopes.fixed_opened_loop i s none = .ok clear := Consulted.run chain

theorem Owners.run {i} (chain : Owners g s i clear) :
    scope.deferred.Scopes.fixed_absence_loop i s g = .ok clear := by
  induction chain with
  | endAt => rw [scope.deferred.Scopes.fixed_absence_loop]
  | outside get stop =>
    rw [scope.deferred.Scopes.fixed_absence_loop]
    simp [scope.Scopes.level,fetch,get,stop]
  | closed get inside body closed _ ih =>
    rw [scope.deferred.Scopes.fixed_absence_loop]
    rcases closed with kind|kind <;>
      simp [scope.Scopes.level,fetch,get,inside,(Admit.body_iff ..).mpr body,kind,ih]
  | @inferred i l a get inside body written branch =>
    rw [scope.deferred.Scopes.fixed_absence_loop]
    cases kind : a.kind <;> simp [kind] at written branch <;>
      simp [scope.Scopes.level,fetch,get,inside,(Admit.body_iff ..).mpr body,kind]

theorem Potential.run {key start} (valid : Ownership.Aligned f.candidates)
    (chain : Potential s f key start clear) :
    deferred.Facts.fixed_lookup_loop start f s key = .ok clear := by
  induction chain with
  | endAt => rw [deferred.Facts.fixed_lookup_loop]
  | outside get stop =>
    rw [deferred.Facts.fixed_lookup_loop]
    simp [scope.Scopes.level,fetch,get,stop]
  | fixed get inside fixed =>
    rw [deferred.Facts.fixed_lookup_loop]
    simp [scope.Scopes.level,fetch,get,inside,fixed]
  | @possible i _ get inside waiting present =>
    obtain ⟨_,read,found⟩ := Ownership.indexed valid i key
    rw [(found ()).mpr present] at read
    rw [deferred.Facts.fixed_lookup_loop]
    simp [scope.Scopes.level,fetch,get,inside,waiting,read,core.option.Option.is_some]
  | @different i _ _ get inside waiting missing _ ih =>
    obtain ⟨answer,read,found⟩ := Ownership.indexed valid i key
    have no : answer = none := by
      cases answer with
      | none => rfl
      | some v => cases v; exact (missing ((found ()).mp rfl)).elim
    subst answer
    rw [deferred.Facts.fixed_lookup_loop]
    simp [scope.Scopes.level,fetch,get,inside,waiting,read,core.option.Option.is_some,ih]

/-- Both bare and dot names. Even two providers cannot settle the
lookup if a more distant inferred owner can acquire the name. -/
theorem lookup {through visible key} (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s through (some site) visible)
    (owners : CheckedOwners s f key site through clear) :
    deferred.Facts.fixed_lookup f s site key through = .ok (visible && clear) := by
  have opened : scope.deferred.Scopes.fixed_opened s site through = .ok visible := levels.run
  rw [deferred.Facts.fixed_lookup.eq_def,opened,bind_ok]
  cases visible
  · simp
  cases owners with
  | missing chain => simp [chain.run valid]
  | providers get chain =>
    simp [scope.Scopes.level,fetch,get,chain.run valid]

private theorem bare {n : graph.Node} {e : graph.Expression} {k : graph.Name}
    (get : g.nodes.val[n.val]? = some e) (read : e.term = .Read k) :
    plain g n = .ok n := by
  rw [plain,plain_loop]
  simp [(Admit.expr_iff ..).mpr get,read]

variable (h : Receiver g s f m p)

include h in
private theorem Receiver.raw :
    «structure».unbraced g p.body = .ok true := by
  obtain ⟨xs,get,empty⟩ := Ownership.source_rows h.opens
  simp [«structure».unbraced,(Admit.body_iff ..).mpr h.storage,h.unbraced,h.localBody,
    alloc.vec.Vec.is_empty,alloc.vec.Vec.length,h.members,get,core.slice.Slice.is_empty,
    Slice.length,empty]

include h in
private theorem Receiver.not_held (key : graph.Name) :
    modules.discover.holder g m key = .ok false := by
  obtain ⟨xs,get,empty⟩ := Ownership.source_rows h.opens
  obtain ⟨ps,stored,noParams⟩ := h.params
  obtain ⟨ys,output,eq⟩ := h.output
  have simple : modules.directive g key h.row.value = .ok none := by
    rcases h.spelling with row | ⟨e,a,b,read,marker⟩
    · simp [modules.directive,row,(Admit.expr_iff ..).mpr h.readAt,h.variableUse]
    · simp [modules.directive,(Admit.expr_iff ..).mpr read,marker]
  simp [modules.discover.holder,modules.discover.holding,(Admit.property_iff ..).mpr h.member,
    (Admit.body_iff ..).mpr h.storage,h.inferred,h.ordinary,graph.Graph.items,fetch,stored,
    alloc.vec.Vec.is_empty,alloc.vec.Vec.length,h.members,get,core.slice.Slice.is_empty,
    Slice.length,Transport.only_some output eq,simple]

include h in
private theorem Receiver.no_load :
    deferred.Facts.loads f g s p.body .ClosedMiss = .ok false := by
  obtain ⟨_,read⟩ := h.prelude
  simp [deferred.Facts.loads,scope.Scopes.level,fetch,h.scopeAt,h.enters,
    (Admit.property_iff ..).mpr read,h.not_held,h.written]

private theorem Receiver.row_head :
    queries.path_head g h.input = .ok h.input := by
  rw [queries.path_head,queries.head]
  simp only [↓reduceIte,bare h.readAt h.variableUse,bind_ok]
  rw [queries.head_loop]
  simp [(Admit.expr_iff ..).mpr h.readAt,h.variableUse]

private def place (entry : graph.Property) : deferred.Place :=
  ⟨entry.body,entry.owner⟩

set_option maxHeartbeats 1600000 in
private theorem Receiver.shape (chain : Opens s (some p.body) clear) :
    deferred.Facts.shape f g s site (place p) .ClosedMiss = .ok
      (if Stable p.body h.facts h.level clear then .Own else .Undecided) := by
  have seen : scope.Scopes.level s p.body = .ok h.level := by
    simp [scope.Scopes.level,fetch,h.scopeAt]
  have opened : scope.deferred.Scopes.fixed_opened s p.body none = .ok clear := chain.run
  have stored := (Admit.body_iff ..).mpr h.storage
  have summary := Lookup.summary h.installed
  have list : deferred.signature g s site (place p) =
      .ok (!h.level.reaches && h.level.fixed_list) := by
    cases depends : h.level.reaches <;>
      simp [deferred.signature,place,stored,h.inferred,seen,h.pending,depends]
  unfold place at list ⊢
  simp [deferred.Facts.shape,stored,queries.Facts.lone,summary,h.lone,h.raw,
    h.row_head,Roles.reference h.binding,h.own,deferred.calculation_receiver,own_input,list,opened,Stable]
  split_ifs <;> simp_all
  rename_i waiting
  have blocked : ¬ (Own p.body h.facts ∧ h.level.reaches = false ∧
      h.level.fixed_list = true ∧ clear = true) := by
    rintro ⟨_,free,fixed,_⟩
    simp [waiting free] at fixed
  exact (ite_eq_right blocked).symm

private theorem Receiver.written_miss (chain : Opens s (some p.body) clear) (unused : Bool) :
    deferred.Facts.written f g s site (place p) unused .ClosedMiss =
      .ok (if Stable p.body h.facts h.level clear then some (place p) else none) := by
  rw [deferred.Facts.written,scope.Index.new,catalog.Catalog.new,bind_ok,bind_ok,
    deferred.Facts.written_loop]
  have stored : graph.Graph.body g (place p).body = .ok h.body :=
    (Admit.body_iff ..).mpr h.storage
  have held : deferred.Facts.loads f g s (place p).body .ClosedMiss = .ok false := h.no_load
  rw [stored,bind_ok,h.localBody]
  by_cases fixed : Stable p.body h.facts h.level clear <;> simp [held,h.shape chain,fixed]

variable {edge : graph.Node} {whereAt : scope.Level}

private theorem Use.direct_check (u : Use g f m p edge) :
    deferred.Facts.fixed_miss f g s site (some edge) =
      deferred.Facts.fixed f g s site u.receiver .ClosedMiss := by
  simp [deferred.Facts.fixed_miss,(Admit.expr_iff ..).mpr u.dot,u.step,
    bare u.endAt u.lookup,Roles.reference u.edgeAt,Roles.reference u.keyAt,
    question,u.certain]

set_option maxHeartbeats 1400000 in
private theorem Receiver.fixed
    {receiver : graph.Node} {expr : graph.Expression} {path : Reference}
    (head : g.nodes.val[receiver.val]? = some expr) (reads : expr.term = .Read p.name)
    (selected : f.references.val[receiver.val]? = some path) (direct : path.resolution = .Direct m)
    (level : s.levels.val[site.val]? = some whereAt)
    (waiting : whereAt.region ≠ 0#usize) (chain : Opens s (some p.body) clear) :
    deferred.Facts.fixed f g s site receiver .ClosedMiss =
      .ok (decide (Stable p.body h.facts h.level clear)) := by
  have seen : scope.Scopes.level s site = .ok whereAt := by
    simp [scope.Scopes.level,fetch,level]
  have get := (Admit.expr_iff ..).mpr head
  have member : deferred.Place.member g m = .ok (place p) := by
    simp [deferred.Place.member,(Admit.property_iff ..).mpr h.member,place]
  have steps (w : walk.Pending graph.Name) :
      deferred.Facts.fixed_loop0 g w receiver = .ok (w,receiver) := by
    rw [deferred.Facts.fixed_loop0]
    simp [get,reads]
  have stop (w : walk.Pending graph.Name) (unused : Bool) :
      deferred.Facts.fixed_loop1 none f g s site .ClosedMiss unused false .ClosedMiss
        w (place p) none true = .ok (.ClosedMiss,place p,none,true) := by
    rw [deferred.Facts.fixed_loop1]
  rw [deferred.Facts.fixed,seen,bind_ok,ite_eq_right waiting,
    Access.unused level,bind_ok]
  simp [walk.Pending.new,bare head reads,steps,get,reads,Roles.reference selected,
    direct,member,deferred.take_step,walk.Pending.pop,stop,h.written_miss chain,
    deferred.hidden]
  split <;> simp_all

/-- A certain miss can keep an already bound input. Its fallback
need not be a lexical error. The same written evidence applies. -/
theorem Receiver.retains
    {receiver : graph.Node} {expr : graph.Expression} {path : Reference}
    (head : g.nodes.val[receiver.val]? = some expr) (reads : expr.term = .Read p.name)
    (selected : f.references.val[receiver.val]? = some path) (direct : path.resolution = .Direct m)
    (level : s.levels.val[site.val]? = some whereAt)
    (waiting : whereAt.region ≠ 0#usize) (chain : Opens s (some p.body) clear) (route : Route) :
    deferred.Facts.retains_input f g s site receiver route =
      .ok (decide (route = .Extension .Always ∧ Stable p.body h.facts h.level clear)) := by
  have result := h.fixed head reads selected direct level waiting chain
  cases route with
  | Extension gap => cases gap <;> simp [deferred.Facts.retains_input,result]
  | _ => simp [deferred.Facts.retains_input]

set_option maxHeartbeats 1400000 in
/-- The actual closed-body gates for a pending direct receiver, with
no hypothesis about whether any module holder in the clause is read.
Both positive and negative outcomes follow from the same tables. -/
theorem Receiver.miss (u : Use g f m p edge)
    (level : s.levels.val[site.val]? = some whereAt)
    (waiting : whereAt.region ≠ 0#usize) (chain : Opens s (some p.body) clear)
    {visible} (consulted : Opens s (some site) visible) :
    scope.deferred.Scopes.fixed_opened s site none = .ok visible ∧
    deferred.Facts.fixed_miss f g s site (some edge) =
      .ok (decide (Stable p.body h.facts h.level clear)) := by
  refine ⟨consulted.run,?_⟩
  rw [u.direct_check]
  exact h.fixed u.head u.reads u.selected u.direct level waiting chain

end RustM4.FixedMiss
