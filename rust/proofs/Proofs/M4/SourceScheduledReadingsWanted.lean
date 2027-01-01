import Proofs.M4.SourceScheduledReadingsResolved
import Proofs.M4.SourceScheduledReadingsOffers
import Proofs.M4.SourceScheduledReadingsPublished
import Proofs.M4.SourceScheduledReadingsLoops

/-! The first state of the walk over an inspected program. The structural
check bounds the nesting of its parts, the clock bounds its reads, and the
levels of the derivation climb without a loop. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceAdmission.SourceBranches
open SourceScheduledChecks hiding Stored rowed
open Access (specified lexicalParent placed physical Forest)
open exposure.checks (Task Denied Walk)

variable {p g : graph.Graph} {s t : scope.Scopes} {l : Loaded} {a b : Analysis}
  {d : materialization.Deferred} {r : reports.Reports} {e : exposure.Exposure} {m : budget.Meter}
  {i : graph.Instance}

private theorem kept (same : Access.Placement.Stable p g) (i : Nat) {x : graph.Algorithm}
    (read : g.bodies.val[i]? = some x) : ∃ y, p.bodies.val[i]? = some y ∧
      x.module = y.module ∧ x.assignment = y.assignment := by
  have eq := congrArg (fun xs : List graph.Algorithm => xs[i]?) same.fields
  simp only [List.getElem?_map,read,Option.map_some] at eq
  obtain ⟨y,hit,one⟩ := Option.map_eq_some_iff.mp eq.symm
  exact ⟨y,hit,(congrArg graph.Algorithm.module one).symm,
    (congrArg graph.Algorithm.assignment one).symm⟩

/-- Identification and completion move no physical level. -/
private theorem physical_kept (same : Access.Placement.Stable p g) (cov : Covers g s t) :
    physical g t = physical p s := by
  have count := same.fixed.length
  have levels : t.levels = s.levels := by rw [cov.frame]
  have up (l : scope.Level) : lexicalParent t l = lexicalParent s l := by
    unfold lexicalParent
    split
    · rename_i n _
      have key := cov.site n.val
      rcases one : s.sites.val[n.val]? with _ | _ | r <;>
        rcases two : t.sites.val[n.val]? with _ | _ | q <;> simp_all
    · rfl
  have base : specified g t = specified p s := by
    unfold specified
    rw [levels]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_zipWith]
    by_cases low : i < g.bodies.val.length
    · obtain ⟨y,hit,one,_⟩ := kept same i (List.getElem?_eq_getElem low)
      rw [List.getElem?_eq_getElem low,hit]
      cases s.levels.val[i]? <;> simp [placed,one,up]
    · rw [List.getElem?_eq_none (by omega : g.bodies.val.length ≤ i),
        List.getElem?_eq_none (by omega : p.bodies.val.length ≤ i)]
  have step : Access.owned g = Access.owned p := by
    funext ls m
    have here : g.bodies.val[m.body.val]?.bind (·.assignment) =
        p.bodies.val[m.body.val]?.bind (·.assignment) := by
      by_cases low : m.body.val < g.bodies.val.length
      · obtain ⟨y,hit,_,one⟩ := kept same m.body.val (List.getElem?_eq_getElem low)
        rw [List.getElem?_eq_getElem low,hit]
        exact one
      · rw [List.getElem?_eq_none (by omega : g.bodies.val.length ≤ m.body.val),
          List.getElem?_eq_none (by omega : p.bodies.val.length ≤ m.body.val)]
    unfold Access.owned
    rw [here]
  unfold physical
  rw [base,step,same.members]

/-- The physical levels of an inspected program form a forest. -/
theorem forested (h : Exposed l a b d g s r e m i) : Forest (physical g s) := by
  have stamp := Access.Placement.identity_stamp h.stamped
  rw [physical_kept (h.facts.stable.trans stamp.stable) h.covers]
  exact h.facts.levels

theorem ranked (h : Exposed l a b d g s r e m i) :
    Ranked g e ∧ e.levels.links.val.length = g.bodies.val.length := by
  have run := h.derived
  rw [h.entry] at run
  obtain ⟨paths,tree,count⟩ := derived_levels run h.whole (forested h)
  exact ⟨fun i low => ⟨_,tree i (count ▸ low)⟩,count⟩

theorem owners (h : Exposed l a b d g s r e m i) : Owners g e :=
  derived_owners h.derived h.whole (ranked h).2

/-- What the walk needs of a rewritten program beside `Standing`. No alias
names an endless chain of receivers, a family or an alias writes no output,
and no list holds more than 100000000 entries. -/
structure Walkable (b : Analysis) : Prop where
  ends : Ending b.program
  silent : ∀ x ∈ b.program.bodies.val, rowed x.kind = false → ∀ v,
    b.program.rows.val[x.output.val]? = some v → v.val = []
  narrow : Narrow b.program 100000000

theorem finite_along {q : graph.Graph} (nodes : q.nodes = g.nodes) {n : graph.Node}
    (h : Finite q n) : Finite g n := by
  induction h with
  | intro read _ ih =>
    rw [nodes] at read
    exact .intro read ih

/-- Identification changes none of these fields. -/
private theorem stamped_body (h : Stamped l a b d g) {x : graph.Algorithm} (hit : x ∈ g.bodies.val) :
    ∃ y ∈ b.program.bodies.val, y.kind = x.kind ∧ y.output = x.output ∧ y.arms = x.arms := by
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
  have same := congrArg (fun xs : List graph.Algorithm => xs[j]?)
    (Access.Placement.identity_stamp h.stamped).fields
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨y,old,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have one := congrArg graph.Algorithm.kind eq
  have two := congrArg graph.Algorithm.output eq
  have three := congrArg graph.Algorithm.arms eq
  exact ⟨y,List.mem_of_getElem? old,one,two,three⟩

theorem storages (h : Stamped l a b d g) : b.program.nodes = g.nodes ∧
    b.program.rows = g.rows ∧ b.program.links = g.links := by
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  exact ⟨slots.1,slots.2.1,slots.2.2.2⟩

theorem ends_along (h : Stamped l a b d g) (ends : Ending b.program) : Ending g := by
  intro x hit t w kind
  obtain ⟨y,old,one,_⟩ := stamped_body h hit
  exact finite_along (storages h).1 (ends y old t w (one.trans kind))

theorem silent_along (h : Stamped l a b d g) (q : Walkable b) : ∀ x ∈ g.bodies.val,
    rowed x.kind = false → ∀ v, g.rows.val[x.output.val]? = some v → v.val = [] := by
  intro x hit kind v read
  obtain ⟨y,old,one,two,_⟩ := stamped_body h hit
  exact q.silent y old (one ▸ kind) v (by rw [(storages h).2.1,two]; exact read)

theorem narrow_along (h : Stamped l a b d g) {k : Nat} (thin : Narrow b.program k) : Narrow g k := by
  obtain ⟨_,rows,links⟩ := storages h
  refine ⟨rows ▸ thin.rows,links ▸ thin.links,fun x hit => ?_⟩
  obtain ⟨y,old,_,_,three⟩ := stamped_body h hit
  exact three ▸ thin.arms y old

/-- The properties of all bodies are the members. -/
theorem broods (h : Exposed l a b d g s r e m i) :
    (g.bodies.val.map fun x : graph.Algorithm => x.properties.val.length).sum =
      g.members.val.length := by
  rw [← h.toStamped.sized.walk,Admit.Walk.total]
  induction g.bodies.val with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.flatMap_cons,List.length_append]

private theorem brood_sum (g : graph.Graph) :
    ∑ j ∈ Finset.range g.bodies.val.length, brood g j =
      (g.bodies.val.map fun x : graph.Algorithm => x.properties.val.length).sum := by
  have all : ∀ xs : List graph.Algorithm, ∑ j ∈ Finset.range xs.length,
      (match xs[j]? with | some b => b.properties.val.length | none => 0) =
        (xs.map fun x : graph.Algorithm => x.properties.val.length).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,Finset.sum_range_succ']
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,ih,List.map_cons,List.sum_cons]
      omega
  exact all g.bodies.val

/-- On 64 bit the walk has room for every task, read and owner. -/
theorem walked_runs (wide : Usize.max ≠ 4294967295) (h : Exposed l a b d g s r e m i)
    (q : Walkable b) {reads : exposure.clause.Reads} (fine : Aligned reads.pieces)
    {n : Usize} {ts : scope.Index graph.Node} (offers : exposure.checks.targets s b.facts = .ok ts)
    {u : scope.Index Unit} (new : scope.Index.new Unit = .ok u) {k : scope.Index Usize}
    (next : scope.Index.new Usize = .ok k) {w : walk.Pending Task}
    (task : walk.Pending.push ⟨alloc.vec.Vec.new Task,0#usize⟩ (.Body i) = .ok w) :
    ∃ xs c, walked g {scopes := s, facts := b.facts, map := b.map} e
        { work := w, bodies := u, nodes := u, bundles := u, targets := ts
          denied := alloc.vec.Vec.new Denied
          paths := { clock := m, reads, limit := core.num.Usize.saturating_add n 1#usize
                     paths := alloc.vec.Vec.new exposure.crossing.Path, known := k
                     owners := u } } = .ok (xs,c) ∧
      ∀ x ∈ xs.val, x.read.val < g.nodes.val.length := by
  have big := SourceScheduledRewriting.wide_max wide
  have view := h.toJudged.toCovered.mapped
  have sized := h.toStamped.sized
  have count := sized.count
  have work : left m ≤ 171798708224 := (Nat.sub_le _ _).trans (derived_work h)
  have room := sized.arena.size
  unfold Host.Storage.cells at room
  have total := broods h
  have sum := brood_sum g
  generalize eqB : g.bodies.val.length = B at *
  generalize eqM : left m = M at *
  have top : reach 100000000 33554432 * 300 + 1 ≤ Usize.max := by unfold reach; omega
  have small : (M + 3*B) * B < Usize.max := by
    have := Nat.mul_le_mul (show M + 3*B ≤ 171899371520 by omega) (show B ≤ 33554432 by omega)
    omega
  have z : Walked a.program g s b.facts b.map e (M + 3*B) (reach 100000000 33554432 * 300 + 1)
      100000000 33554432 := by
    refine ⟨view,ends_along h.toStamped q.ends,by rw [eqB]; omega,by omega,top,(ranked h).1,by omega,
      narrow_along h.toStamped q.narrow,fun x hit => ?_,silent_along h.toStamped q⟩
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : graph.Algorithm =>
      x.properties.val.length) hit)
    omega
  generalize eqK : reach 100000000 33554432 = K at *
  obtain ⟨T,eqT⟩ : ∃ T, T = K * 300 + 1 := ⟨_,rfl⟩
  rw [← eqT] at z top
  obtain ⟨j,f,root,low,lay,all,below⟩ := h.toMeasured.shallow
  cases Option.some.inj (root.symm.trans h.entry)
  have nested := (nested_below lay 300).1 i (all ▸ (Host.Storage.within g _).mpr low) below
  obtain ⟨v,run,heap⟩ := finishes ((heap_new (Fits g T K) T).push_runs (y := .Body i)
    ⟨300,nested,by omega⟩ (by omega) top)
  cases Result.ok_injective (run.symm.trans task)
  obtain ⟨_,same,bodies,none,owed1⟩ := finishes (kept_new Unit B 1)
  cases Result.ok_injective (same.symm.trans new)
  obtain ⟨_,same,owns,_,_⟩ := finishes (kept_new Unit (M + 3*B) B)
  cases Result.ok_injective (same.symm.trans new)
  obtain ⟨_,same,known,blank,owed2⟩ := finishes (kept_new Usize B 3)
  cases Result.ok_injective (same.symm.trans next)
  obtain ⟨_,same,aligned⟩ := finishes (targets_aligned view.ground view.held h.facts.providers)
  cases Result.ok_injective (same.symm.trans offers)
  have fee : owed u (fun i _ => 1 + brood g i) B 1 ≤ 33554432 := by
    rw [owed1,Finset.sum_product]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
      smul_eq_mul,mul_one,one_mul]
    omega
  have marks : owed k (fun _ _ => 1) B 3 = B * 3 := by
    rw [owed2,Finset.sum_const,Finset.card_product,Finset.card_range,Finset.card_range]
    simp
  have clear : u.entries.val.length = 0 := by rw [none]; rfl
  have start : Going g (M + 3*B) M M M M
      { work := w, bodies := u, nodes := u, bundles := u, targets := ts
        denied := alloc.vec.Vec.new Denied
        paths := { clock := m, reads, limit := core.num.Usize.saturating_add n 1#usize
                   paths := alloc.vec.Vec.new exposure.crossing.Path, known := k
                   owners := u } } := by
    refine ⟨by rw [eqB]; exact bodies,⟨bodies.aligned,by dsimp only; omega⟩,
      ⟨bodies.aligned,by rw [eqB]; dsimp only; omega⟩,aligned,by simp; omega,by simp,
      ⟨by rw [eqB]; exact known,by simp [blank],?_,by simp,fine,.inr ⟨by rw [eqB]; exact owns,
        by rw [eqB]; exact small⟩⟩⟩
    rw [eqB]
    dsimp only
    rw [marks]
    simp
    omega
  have own : Owned g e
      { work := w, bodies := u, nodes := u, bundles := u, targets := ts
        denied := alloc.vec.Vec.new Denied
        paths := { clock := m, reads, limit := core.num.Usize.saturating_add n 1#usize
                   paths := alloc.vec.Vec.new exposure.crossing.Path, known := k
                   owners := u } } := .inr (owners h)
  subst eqM
  obtain ⟨⟨xs,c⟩,done,low⟩ := finishes (walks_runs z (left m + 1) _ (Nat.lt_succ_self _)
    (by rw [eqK]; exact ⟨_,heap⟩) start own)
  exact ⟨xs,c,done,low⟩

end RustM4.Configured.SourceScheduledReadings
