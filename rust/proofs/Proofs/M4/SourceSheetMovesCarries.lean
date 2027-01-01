import Proofs.M4.SourceSheetMovesOutlets

/-! The restriction of Carries to the published tree. Keep every body
header, including native ones. Only scheduled owners redirect their
edges. The parser also stores shells with the old argument lists. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open Configured.SourceSettling (Placed)
open SourceImage.Discovery (Job)

variable {o : Opening} {s : Settled o} {q : Detected o} {d : Cast}

def Active (o : Opening) (i : graph.Instance) :=
  i = 0#usize ∨ ∃ d, o.c = some d ∧ i = d.prop.body

structure Publication (s : Settled o) (h : graph.Graph) (u : Move) : Prop where
  bodies : ∀ (i : graph.Instance) x, o.l.program.bodies.val[i.val]? = some x →
    ∃ y, h.bodies.val[i.val]? = some y ∧ y.kind = x.kind ∧
      (Active o i → y.opens = u.row x.opens ∧ y.output = u.row x.output) ∧
      (x.kind = .Written ∨ x.kind = .Native .Namespace → y.parameters = x.parameters) ∧
      (i = 0#usize → Vacant o.l.program x → Vacant h y)
  rows : ∀ i ns, Bundle o.l.program i ns → (ns = [] ∨ ∃ p, Outlet s p i) → Bundle h (u.row i) (ns.map u.node)
  nodes : ∀ (i : graph.Node) x, o.l.program.nodes.val[i.val]? = some x → Placed s.u i →
    ∃ y, h.nodes.val[(u.node i).val]? = some y ∧ Moved u.node u.row x y

/-- A reference outside the scope walk has storage but no formal role. -/
def Unused (s : Settled o) :=
  ∀ i k, Reads o.l.program i k → ¬Placed s.u i →
    ∃ r, s.f.references.val[i.val]? = some r ∧ ∀ b, r.resolution ≠ .Parameter b

noncomputable def move (q : Detected o) : Move := ⟨dest q.map,target q⟩

theorem Tour.rows (pass : Tour q) (row : Bundle o.l.program r xs)
    (visible : xs = [] ∨ ∃ p, Outlet q.toSettled p r) :
    Bundle q.h (SourceSheetMoves.target q r) (xs.map (dest q.map)) := by
  rcases visible with rfl|⟨j,out⟩
  · obtain ⟨eq,new⟩ := pass.still row (by simp)
    rwa [eq]
  obtain ⟨t,send,_,old,moved,_⟩ := pass.delivers out
  cases same_row old row
  rwa [pass.target (t := t) ⟨j,out,send⟩]

private theorem current {x} (pass : Tour q)
    (read : o.l.program.nodes.val[n.val]? = some x) (live : Placed q.u n) :
    ∃ y, q.h.nodes.val[(dest q.map n).val]? = some y ∧
      Moved (dest q.map) (target q) x y := by
  obtain ⟨_,y,get,hit,site,extent,shape⟩ := pass.copies n live
  cases Option.some.inj (get.symm.trans read)
  refine ⟨y,hit,site,extent,?_⟩
  generalize eq : x.term = term at shape ⊢
  cases term <;> dsimp only <;> try trivial
  · obtain ⟨t,form,_⟩ := shape
    have same := pass.target (t := t) ⟨_,.call live read eq,by simp [port,hit,form]⟩
    rw [same]
    exact form

theorem Tour.published (pass : Tour q) : Publication q.toSettled q.h (move q) := by
  refine ⟨?_,fun _ _ row => pass.rows row,fun _ _ get live => current pass get live⟩
  intro id x read
  suffices ∃ t, q.h.bodies.val[id.val]? = some {x with output := t} ∧
      (Active o id → SourceSheetMoves.target q x.opens = x.opens ∧
        SourceSheetMoves.target q x.output = t) by
    obtain ⟨t,get,edges⟩ := this
    refine ⟨_,get,rfl,fun hit => ⟨(edges hit).1.symm,(edges hit).2.symm⟩,fun _ => rfl,?_⟩
    rintro _ ⟨ps,hit,nil⟩
    exact ⟨ps,by rw [pass.growth.patterns]; exact hit,nil⟩
  by_cases root : id = 0#usize
  · subst id
    cases Option.some.inj (read.symm.trans (way o).body)
    obtain ⟨t,get,_⟩ := pass.first
    exact ⟨t,get,fun _ => ⟨pass.empty (way o).opens,pass.target ⟨_,.root,by
      simp only [port,get,Option.map_some]⟩⟩⟩
  by_cases inner_ : ∃ d, o.c = some d ∧ id = d.prop.body
  · obtain ⟨d,hd,rfl⟩ := inner_
    cases Option.some.inj (read.symm.trans (inner hd).1.read)
    obtain ⟨t,get,_⟩ := pass.second _ hd
    exact ⟨t,get,fun _ => ⟨pass.empty (inner hd).1.opens,pass.target ⟨_,.body hd,by
      simp only [port,get,Option.map_some]⟩⟩⟩
  have other := fun d (hd : o.c = some d) (same : id = d.prop.body) => inner_ ⟨_,hd,same⟩
  exact ⟨x.output,(pass.other id root other).trans read,fun hit =>
    (inner_ (hit.resolve_left root)).elim⟩

theorem Tour.visits (pass : Tour q) (unused : Unused q.toSettled) :
    ∀ i k, Reads o.l.program i k → Visit q i ((move q).node i) := by
  intro i k read
  by_cases live : Placed q.u i
  · exact pass.seen i live
  obtain ⟨ref,hit,other⟩ := unused _ _ read live
  obtain ⟨x,get,form⟩ := read
  change Visit q i (dest q.map i)
  rw [pass.fixed i (List.getElem?_eq_some_iff.mp get).choose live]
  refine ⟨_,_,_,_,.refl _,(Steady.refl _).origins,?_,pass.growth.kept,pass.origins⟩
  change q.f.references.val[i.val]? = some ref at hit
  cases eq : ref.resolution <;> try exact (other _ eq).elim
  all_goals simp [overlay.Map.detector,overlay.Map.children,graph.Graph.expr,
    «structure».Facts.reference,fetch,get,form,hit,eq]

end RustM4.Sheet.SourceSheetMoves
