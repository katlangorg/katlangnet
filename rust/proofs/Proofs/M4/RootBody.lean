import Proofs.M4.RootTour
import Proofs.M4.QueueCharges

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
  {map : overlay.Map} {id : graph.Instance} {a : graph.Algorithm} {f z : Flow}

def holders (it : Iter graph.Member) (f : Flow) (g : graph.Graph) (s : scope.Scopes)
    (facts : «structure».Facts) (map : overlay.Map) (id : graph.Instance) :=
  exposure.collect.Flow.collect_loop0_loop0 it f g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads facts map id

def later (it : Iter graph.Instance) (f : Flow) (g : graph.Graph) (s : scope.Scopes)
    (facts : «structure».Facts) (map : overlay.Map) (id : graph.Instance) :=
  exposure.collect.Flow.collect_loop0 it f g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads facts map (some id)

/-- The root is the first scope the builder enlists. Its opens are
processed before output. Holder expressions and other scopes follow. -/
structure Pass (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) : Prop where
  head : ∃ rest, s.order.val = id::rest ∧ id ∉ rest
  level : ∃ l, s.levels.val[id.val]? = some l ∧ l.ingress = some .Root
  fields : Fields g s facts map id
  opens : ∀ x y, exposure.paths.Flow.opens x g s facts map id = .ok y → Keeps id x y
  hidden : ∀ it x y, holders it x g s facts map id = .ok y → Keeps id x y
  outer : ∀ (it : Iter graph.Instance) x y, id ∉ it.slice.val.drop it.i →
    later it x g s facts map id = .ok y → Keeps id x y

structure Collected (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) (a : graph.Algorithm) (z : Flow) : Prop where
  unique : z.row_slots.val.Nodup
  attached : ∀ i ∈ z.row_slots.val, Attached id z i
  called : ∃ v, g.rows.val[a.output.val]? = some v ∧
    List.Forall₂ (Scans g s facts map id) v.val z.row_slots.val

theorem Collected.keep (h : Collected g s facts map id a f) (more : Keeps id f z) :
    Collected g s facts map id a z := by
  constructor
  · rw [more.order]; exact h.unique
  · rw [more.order]; exact fun i hit => more.ports _ (h.attached i hit)
  · rw [more.order]; exact h.called

theorem collected_body (pass : Pass g s facts map id) (empty : f.row_slots.val = [])
    (stored : g.bodies.val[id.val]? = some a) (kind : a.kind = .Inferred)
    (run : exposure.collect.Flow.body f g s facts map id (some id) = .ok z) :
    Recorded f z ∧ (z.clock.failure = none → Collected g s facts map id a z) := by
  obtain ⟨l,level,ingress⟩ := pass.level
  have body : graph.Graph.body g id = .ok a := by simp [graph.Graph.body,fetch,stored]
  have scopeAt : scope.Scopes.level s id = .ok l := by simp [scope.Scopes.level,fetch,level]
  simp only [exposure.collect.Flow.body,body,scopeAt,bind_ok,ingress,kind] at run
  obtain ⟨x,opened,run⟩ := returned run
  cases rows : g.rows.val[a.output.val]? with
  | none => simp [graph.Graph.bundle_items,fetch,rows] at run
  | some v =>
    have output : graph.Graph.bundle_items g a.output = .ok (alloc.vec.Vec.deref v) := by
      simp [graph.Graph.bundle_items,fetch,rows]
    simp only [output,bind_ok,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at run
    obtain ⟨travel,outcome⟩ := tour pass.fields (rest_start (alloc.vec.Vec.deref v)) run
    refine ⟨(pass.opens _ _ opened).recorded.trans travel,fun clear => ?_⟩
    obtain ⟨ks,t⟩ := outcome clear
    have same : z.row_slots.val = ks := by
      simpa [(pass.opens _ _ opened).order,empty] using t.appended
    exact ⟨same.symm ▸ t.unique,by rw [same]; exact t.attached,
      v,rows,by rw [same]; simpa only [deref_val] using t.called⟩

theorem collected (pass : Pass g s facts map id) (empty : f.row_slots.val = [])
    (clear : z.clock.failure = none) (stored : g.bodies.val[id.val]? = some a)
    (kind : a.kind = .Inferred)
    (run : exposure.collect.Flow.collect f g s facts map (some id) = .ok z) :
    Recorded f z ∧ Collected g s facts map id a z := by
  obtain ⟨rest,order,once⟩ := pass.head
  have start : Rest ⟨alloc.vec.Vec.deref s.order,0⟩ (id::rest) := by simp [Rest,order]
  obtain ⟨j,next,tail⟩ := more start
  simp only [exposure.collect.Flow.collect,core.slice.Slice.iter,bind_ok] at run
  rw [exposure.collect.Flow.collect_loop0,next] at run
  simp only [bind_ok,uncurry_apply_pair] at run
  obtain ⟨⟨b,m⟩,charge,run⟩ := returned run
  cases b with
  | false =>
    cases Result.ok_injective run
    exact (stopped charge clear).elim
  | true =>
    obtain ⟨x,body,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨it,_,run⟩ := returned run
    obtain ⟨y,held,run⟩ := returned run
    obtain ⟨during,rows⟩ := collected_body pass (f := {f with clock := m}) empty stored kind body
    have free : id ∉ j.slice.val.drop j.i := by rw [show j.slice.val.drop j.i = rest from tail]; exact once
    have members := pass.hidden it _ y held
    have others := pass.outer j _ _ free run
    have result := rows ((members.recorded.trans others.recorded) clear).1
    have first : Recorded f {f with clock := m} := (Charge.spend charge).recorded
    exact ⟨first.trans (during.trans (members.recorded.trans others.recorded)),
      (result.keep members).keep others⟩

end RustM4.Access.Root
