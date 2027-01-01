import Proofs.M4.SourceAliasOutputs
import Proofs.M4.SourceAliasHolders

/-! Follow a body through its two publications and the alias step.
The two maps need not agree. The second may rewrite the detector's
copy, while the entry for the original node still points to the copy. -/

namespace RustM4.Configured.AliasTrace

open Aeneas.Std katlang_kernel Ownership

variable {g h : graph.Graph} {id : graph.Instance} {target : graph.Node}
  {l : scope.Level} {det edit final : overlay.Map} {a b : graph.Algorithm}
  {ref runtime : Bool}

private theorem unique {r : graph.Rows} {xs ys}
    (first : containsRows g r xs) (second : containsRows g r ys) : xs = ys := by
  obtain ⟨_,u,rfl⟩ := first
  obtain ⟨_,v,rfl⟩ := second
  cases Option.some.inj (u.symm.trans v)
  rfl

private theorem one {m : overlay.Map} {ns}
    (all : List.Forall₂ (Out m) ns [target]) :
    ∃ n p, ns = [n] ∧ m.places.val[n.val]? = some p ∧ p.rewritten = target := by
  cases all with
  | cons head tail =>
    cases tail
    obtain ⟨p,read,same⟩ := head
    exact ⟨_,p,rfl,read,same.symm⟩

/-- Newly installed aliases take their target from the one real
output at the entry to the alias pass. The zero row is a normal,
readable row and must be empty. -/
theorem source_alias_step {f : «structure».Facts} {sel : signature.Selection}
    (body : g.bodies.val[id.val]? = some a)
    (fresh : ∀ t r u, a.kind ≠ .Alias t r u)
    (run : rewrite.alias g edit f sel id = .ok h)
    (here : h.bodies.val[id.val]? = some b)
    (isAlias : b.kind = .Alias target ref runtime) :
    containsRows g a.output [target] ∧ b.output = 0#usize ∧ h.rows = g.rows := by
  rcases Transport.publish body run with rfl | ⟨n,r,u,claim,move⟩
  · cases Option.some.inj (body.symm.trans here)
    exact (fresh _ _ _ isAlias).elim
  · cases Option.some.inj (move.here.symm.trans here)
    change graph.Definition.Alias n r u = .Alias target ref runtime at isAlias
    cases isAlias
    have rows := congrArg graph.Graph.rows move.arena
    exact ⟨claim.row,rfl,rows⟩

/-- Inputs of the two calls. The initial physical output and the
written list come from the same body. Intervening visits may change
signatures or append graph entries, but must preserve this output.
Only the entries for rows of this body need to survive later steps. -/
structure Visits (id : graph.Instance) (l : scope.Level) (final : overlay.Map)
    (b : graph.Algorithm) where
  source : graph.Graph
  entered : graph.Graph
  ready : graph.Graph
  copied : graph.Graph
  current : graph.Graph
  before : graph.Graph
  after : graph.Graph
  result : graph.Graph
  det : overlay.Map
  edit : overlay.Map
  facts : «structure».Facts
  selection : signature.Selection
  original : Written source id l.written.val
  start : ∀ ns, RowsAt source id ns → RowsAt entered id ns
  firstHolders : Containers entered det id l.written.val ready
  detect : overlay.Map.publish det ready id = .ok copied
  kept : ∀ ns, RowsAt copied id ns → RowsAt current id ns
  lastHolders : Containers current edit id l.written.val before
  newBody : ∀ x, before.bodies.val[id.val]? = some x → ∀ t r u, x.kind ≠ .Alias t r u
  publish : overlay.Map.publish edit before id = .ok after
  install : rewrite.alias after edit facts selection id = .ok result
  fields : ∃ x, result.bodies.val[id.val]? = some x ∧ x.kind = b.kind ∧ x.output = b.output
  detected : ∀ n p, det.places.val[n]? = some p →
    (∃ r ∈ l.written.val, r.value.val = n) →
    ∃ u, final.places.val[n]? = some u ∧ u.detected = p.rewritten
  rewritten : ∀ n p, edit.places.val[n]? = some p →
    (∃ r ∈ l.written.val, ∃ u, final.places.val[r.value.val]? = some u ∧ u.detected.val = n) →
    ∃ u, final.places.val[n]? = some u ∧ u.rewritten = p.rewritten

/-- Both publications are executed. Recover the raw and detected
indices and the final address, retaining every interleaved assignment. -/
theorem source_alias_trace (path : Visits id l final b)
    (isAlias : b.kind = .Alias target ref runtime) :
    b.output = 0#usize ∧
    ∃ raw p q, RowsAt path.source id [raw] ∧
      l.written.val.filter output = [⟨raw,id,.Output 0#usize⟩] ∧
      final.places.val[raw.val]? = some p ∧
      final.places.val[p.detected.val]? = some q ∧ q.rewritten = target := by
  obtain ⟨x,ns,_,_,_,read,rows,_⟩ := path.original
  obtain ⟨_,todo,holders⟩ := path.firstHolders
  obtain ⟨_,arrived,original⟩ :=
    source_holder_rows todo (path.start ns ⟨x,read,rows⟩) holders
  obtain ⟨_,ys,stored,physical,first,_⟩ := source_publish_rows arrived original path.detect
  obtain ⟨_,more,lastHolders⟩ := path.lastHolders
  obtain ⟨y,atY,result⟩ :=
    source_holder_rows more (path.kept ys ⟨_,stored,physical⟩) lastHolders
  obtain ⟨z,zs,atZ,placed,second,_,_,kind,_⟩ := source_publish_rows atY result path.publish
  have fresh : ∀ t r u, z.kind ≠ .Alias t r u := by rw [kind]; exact path.newBody y atY
  obtain ⟨_,here,shape,back⟩ := path.fields
  obtain ⟨single,zero,_⟩ := source_alias_step atZ fresh path.install here (shape.trans isAlias)
  have last := unique placed single
  subst zs
  obtain ⟨n,q,rfl,step,endAt⟩ := one second
  obtain ⟨raw,p,rfl,old,copied⟩ := one first
  have filtered := source_single_output path.original read rows
  have mem : (⟨raw,id,.Output 0#usize⟩ : scope.Row) ∈ l.written.val := by
    have entry : (⟨raw,id,.Output 0#usize⟩ : scope.Row) ∈ l.written.val.filter output := by
      rw [filtered]
      exact List.mem_singleton_self _
    exact (List.mem_filter.mp entry).1
  obtain ⟨start,atStart,same⟩ := path.detected _ _ old ⟨_,mem,rfl⟩
  have moved := same.trans copied
  obtain ⟨finish,atEnd,rewritten⟩ :=
    path.rewritten _ _ step ⟨_,mem,start,atStart,congrArg UScalar.val moved⟩
  exact ⟨back.symm.trans zero,raw,start,finish,⟨x,read,rows⟩,filtered,atStart,
    by rw [moved]; exact atEnd,rewritten.trans endAt⟩

end RustM4.Configured.AliasTrace
