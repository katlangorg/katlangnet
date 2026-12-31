import Proofs.M4.FirstExclusions
import Proofs.M4.SourceScheduleInitial
import Proofs.M4.SourceScheduledSettlementTrace

/-! The scope tables of an admitted opening satisfy the fixed part of the
settlement invariant. The depth check of the source bounds both the way up
from every level and every expression that a level records. The address
check covers all names except those of plain reads, which are asked for
here. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas.Std katlang_kernel RustM2 Ownership Structural SourceScheduledTables
open SourceImage SourceAdmission.SourceBranches Lookup

/-- Every plain read names a word of the program. -/
def Reads (g : graph.Graph) : Prop :=
  ∀ e ∈ g.nodes.val, ∀ k, e.term = .Read k → k.val < g.names.words.val.length

theorem Reads.named {g : graph.Graph} (reads : Reads g) (edges : Edges g) : Named g := by
  intro e hit
  have stored := reads e hit
  rcases edges.termsAt e hit with place | ⟨k,read⟩
  · generalize e.term = t at place stored ⊢
    cases place with
    | grace => exact ⟨(by rintro k (h|h) <;> cases h),by nofun⟩
    | hole => exact ⟨(by rintro k (h|h) <;> cases h),by nofun⟩
    | ordinary bound =>
      refine ⟨?_,?_⟩
      · rintro k (rfl|rfl)
        · exact stored k rfl
        · exact bound
      rintro m k x o c rfl
      exact bound.2.1
  refine ⟨?_,fun m k' x o c h => by rw [read] at h; cases h⟩
  rintro k' (h|h)
  · exact stored k' h
  rw [read] at h
  cases h

/-- What `begin` hands to the settlement. -/
theorem opened {l a old root} (run : katlang_kernel.begin l = .ok (a,old,root)) :
    a.program = l.program ∧ «structure».Facts.empty l.prelude = .ok a.facts ∧
      scope.build l.program l.prelude root = .ok a.scopes := by
  rw [katlang_kernel.begin] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,scopes,run⟩ := returned run
  obtain ⟨_,start,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,start,scopes⟩

variable {g : graph.Graph} {d : Diagram} {p : prelude.Prelude} {s last : scope.Scopes}

private theorem paired {α β : Type} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys) :
    ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y := by
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro i x read
    cases i with
    | zero =>
      cases Option.some.inj read
      exact ⟨_,rfl,head⟩
    | succ i => exact ih i x read

private theorem climbs (flags : List.Forall₂ (fun old now : scope.Level =>
    now.parent = old.parent ∧ now.ingress = old.ingress ∧ now.written = old.written ∧
      now.occurrences = old.occurrences) last.levels.val s.levels.val) {k : Nat}
    {i : graph.Instance} (h : Chain last.levels.val k i) : Climb s k (some i) := by
  induction h with
  | top read _ free =>
    obtain ⟨u,new,same,_⟩ := paired flags _ _ read
    exact .up new (by rw [same,free]; exact .top _)
  | up read _ above _ ih =>
    obtain ⟨u,new,same,_⟩ := paired flags _ _ read
    exact .up new (by rw [same,above]; exact ih)

private theorem rising (sites : s.sites = last.sites) (held : ∀ (n : graph.Node) r,
    last.sites.val[n.val]? = some (some r) → Written g n) {n : graph.Node}
    (h : Rise last.sites.val n) : Rising g s n := by
  induction h with
  | top read free =>
    refine .top fun r new => ?_
    rw [sites,read] at new
    cases new
    exact free
  | @up n m r read above rest ih =>
    refine .up (by rw [sites]; exact read) above ?_ ih
    cases rest with
    | top known _ => exact held m _ known
    | up known _ _ => exact held m _ known

private theorem ground_of (shape : Shape g)
    (outside : ∀ b, g.bodies.val[p.owner.val]? = some b ∨ g.bodies.val[p.math.val]? = some b →
      b.kind ≠ .Inferred) {entry} (source : Completion.ScopeOrigins g p entry s)
    (form : Layout g .Source d) (walk : ∀ i, entry = some i → Under d 300 (.Body i))
    (inside : ∀ i : graph.Instance, Under d 300 (.Body i) → i.val < g.bodies.val.length)
    (named : Named g) (tables : Tables s) (excluded : Aligned s.excluded)
    (outputs : ∀ a ∈ g.bodies.val, a.output.val < g.rows.val.length)
    (members : ∀ x ∈ g.members.val, x.body.val < g.bodies.val.length) :
    Ground g s 302 ∧ ∀ (i : Nat) l a, s.levels.val[i]? = some l → g.bodies.val[i]? = some a →
      a.kind = .Inferred → ∀ r ∈ l.written.val, Written g r.value := by
  obtain ⟨last,track,sites,order,flags⟩ := tracked shape outside source form walk
  have size := (ordered_origins source).1
  have follow {n : graph.Node} (h : Under d 300 (.Expr n)) : Written g n :=
    (h.tall form named).weaken (by omega)
  have older := fun (i : Nat) l read => paired (List.Forall₂.flip flags) i l read
  refine ⟨⟨size,?_,?_,?_,outputs,members,tables.properties,?_,tables.binders,tables.promotions,
    excluded,?_,fun i hit => inside i (track.order i (order ▸ hit)),?_⟩,?_⟩
  · intro i low
    have read := List.getElem?_eq_getElem (size ▸ low : i.val < s.levels.val.length)
    obtain ⟨old,was,parent,ingress,_⟩ := older i.val _ read
    by_cases idle : old.ingress = none
    · refine .up read ?_
      rw [parent,track.idle old (List.mem_of_getElem? was) idle]
      exact .top _
    exact climbs flags (track.entered i old was idle)
  · intro l mem n hit
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨old,was,_,_,_,uses⟩ := older i l read
    exact follow (track.uses old (List.mem_of_getElem? was) n (uses ▸ hit))
  · intro i hit a read
    have under := (track.order i (order ▸ hit)).opens form read
    have arcs : Children g false (.Rows a.opens false) (d.edges (.Rows a.opens false)) :=
      form.arcs _ under.1
    generalize d.edges (.Rows a.opens false) = xs at arcs
    cases arcs with
    | rows row =>
      exact ⟨_,row,fun n mem => follow ((under.entry form row mem).raise (by omega))⟩
  · intro i n m hit
    obtain ⟨x,stored,_⟩ := (indexed_slots source hit).2.1
    exact (List.getElem?_eq_some_iff.mp stored).choose
  · intro n
    by_cases known : ∃ r, last.sites.val[n.val]? = some (some r)
    · obtain ⟨r,read⟩ := known
      exact rising sites (fun n r read => follow (track.sites n r read).2) (track.sites n r read).1
    refine .top fun r read => (known ⟨r,?_⟩).elim
    rwa [← sites]
  · intro i hit l read r mem
    obtain ⟨old,was,_,_,rows,_⟩ := older i.val l read
    exact follow (track.kept i (order ▸ hit) old was r (rows ▸ mem))
  intro i l a read stored kind r hit
  obtain ⟨old,was,_,_,rows,_⟩ := older i l read
  exact follow (track.rows i old a was stored kind r (rows ▸ hit))

/-- Every admitted opening starts from sound tables. -/
theorem entry_ground (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (reads : Reads l.program) :
    Ground a.program a.scopes 302 ∧ ∀ (i : Nat) x b, a.scopes.levels.val[i]? = some x →
      a.program.bodies.val[i]? = some b → b.kind = .Inferred →
        ∀ r ∈ x.written.val, Written a.program r.value := by
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,built⟩ := opened start
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,edges,entered⟩ := input
  rw [same]
  obtain ⟨_,direct⟩ := acquired_names run
  obtain ⟨owned,_⟩ := PropertyOwners.acquisition_positions run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,top,kind,_⟩,⟨_,_,group,other,_⟩,_⟩ :=
    Idle.acquired_catalogue image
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
  cases Result.ok_injective (check.symm.trans entered.2.2)
  obtain ⟨view,form,all,below,_⟩ := views i enter
  have held {x : Part} : x ∈ view.nodes ↔ Host.Storage.InRange l.program x := by
    rw [all]
    exact Host.Storage.within ..
  refine ground_of shape outside first.owners form ?_ (fun _ under => held.mp under.1)
    (reads.named edges) first.tables (Enrollment.first_exclusions built).2
    (fun b hit => (edges.entries b hit).2.1) edges.members
  intro j hit
  cases Option.some.inj (enter.symm.trans hit)
  obtain ⟨_,_,_,stored⟩ := image.position read enter
  exact ⟨held.mpr (List.getElem?_eq_some_iff.mp stored).choose,below.mp rfl⟩

end RustM4.Configured.SourceScheduledSettlement
