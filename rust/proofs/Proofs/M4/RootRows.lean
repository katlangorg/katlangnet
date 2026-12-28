import Proofs.M4.ExposureRoute
import Proofs.M4.Prefix
import Proofs.M4.RootPorts
import Proofs.M4.RootRest
import Proofs.M4.RootInitial
import Proofs.M4.PortCollect
import Proofs.M4.RootEnlist
import Proofs.M4.RowPatterns

/-! Composition at the call that actually installed the row metadata.
The traversal frame preserves existing ports. The root loop constructs
the associations between occurrences, stored nodes and network slots. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

open Ownership

/-- A position-by-position account of the early gate. The source of
the binders is the stored signature of the root that was inspected. -/
def RowEvidence (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) (e : exposure.Exposure) (r : exposure.rows.RowInputs)
    (spell : graph.Name → KatLang.Ident) (wired : KatLang.Algorithm) : Prop :=
  ∃ a v ps, g.bodies.val[id.val]? = some a ∧ a.kind = .Inferred ∧
    g.patterns.val[a.parameters.val]? = some v ∧ Cardinality.required v.val = true ∧
    Patterns.Expansion g v.val ps ∧
    ∃ d : Network, Routed d ∧ Root.Visits g s facts map id a d ∧
    Rows.Paired g id a d e spell wired ∧ Rows.Names g spell r ∧
    ∃ ns needs, (∀ j n, needs j n = true ↔ ∃ slot, d.rows[j]? = some slot ∧
        Reaches d slot ⟨n,id⟩) ∧
      Rows.Required (Patterns.binders ps) needs d.rows.length (r.names.val.map (·.val)) ∧
      Rows.First (r.names.val.map (·.val)) r.first.val ns ∧
      KatLang.rootRowGate? wired (Rows.written r spell) =
        some (wired.output.take r.first.val,ns.map spell)

/-- With no table the root either accepts an empty supply or it needs
inputs which none of its output rows requires. In the latter case the
lack of a row is justified for every binder at every stored position. -/
def GateReport (g : graph.Graph) (s : scope.Scopes) (facts : «structure».Facts)
    (map : overlay.Map) (id : graph.Instance) (e : exposure.Exposure)
    (spell : graph.Name → KatLang.Ident) (wired : KatLang.Algorithm)
    (gate : exposure.rows.Gate) : Prop :=
  match e.rows with
  | some r => gate = .Before r.first ∧ RowEvidence g s facts map id e r spell wired
  | none => ∃ a v, g.bodies.val[id.val]? = some a ∧ a.kind = .Inferred ∧
      g.patterns.val[a.parameters.val]? = some v ∧
      ((Cardinality.required v.val = false ∧ gate = .Ready) ∨
       (Cardinality.required v.val = true ∧ gate = .Whole a.parameters ∧
        KatLang.rootRowGate? wired [] = none ∧
        ∃ ps d, Patterns.Expansion g v.val ps ∧ Routed d ∧ Root.Visits g s facts map id a d ∧
          Rows.Paired g id a d e spell wired ∧
          ∀ (j : Nat) slot, d.rows[j]? = some slot → ∀ n ∈ Patterns.binders ps,
            ¬ Reaches d slot ⟨n,id⟩))

private theorem omitted {e : exposure.Exposure} {g : graph.Graph} {id : graph.Instance}
    {a : graph.Algorithm} {v : alloc.vec.Vec graph.Pattern}
    (stored : g.bodies.val[id.val]? = some a)
    (params : g.patterns.val[a.parameters.val]? = some v) (noneAt : e.rows = none) :
    exposure.rows.Exposure.gate e g id =
      .ok (if Cardinality.required v.val then .Whole a.parameters else .Ready) := by
  obtain ⟨_,answer,_,empty⟩ := Rows.gate e stored params
  rw [answer,empty (by simp [noneAt])]

theorem network_rows {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
    {map : overlay.Map} {id : graph.Instance} {m t : budget.Meter} {b : Bool}
    {e : exposure.Exposure} {a : graph.Algorithm}
    (run : exposure.derive g s facts map (some id) b m = .ok (e,t))
    (complete : e.complete = true)
    (stored : g.bodies.val[id.val]? = some a) (inferred : a.kind = .Inferred)
    {v : alloc.vec.Vec graph.Pattern}
    (params : g.patterns.val[a.parameters.val]? = some v)
    (required : Cardinality.required v.val = true)
    {ps : List graph.Pattern} (tree : Patterns.Expansion g v.val ps)
    (space : (Patterns.binders ps).length ≤ Usize.max)
    (entry : Ownership.Starts s id) (order : Forest (physical g s)) :
    ∃ (d : Network) (needs : Nat → graph.Name → Bool),
      Routed d ∧ Root.Visits g s facts map id a d ∧
      (∀ j n, needs j n = true ↔ ∃ slot, d.rows[j]? = some slot ∧
        Reaches d slot ⟨n,id⟩) ∧
      match e.rows with
      | none => ∀ j, j < d.rows.length → Rows.inOrder (Patterns.binders ps) (needs j) = []
      | some r => Rows.Current r id a ∧
        Rows.Required (Patterns.binders ps) needs d.rows.length (r.names.val.map (·.val)) ∧
        ∃ ns, Rows.First (r.names.val.map (·.val)) r.first.val ns := by
  obtain ⟨_,proof⟩ := derived run complete
  obtain ⟨new,start,final,created,collected,solved,_,rows,_,clock⟩ := proof.actual
  obtain ⟨empty,initial,length,plan,paths,tree'⟩ :=
    Root.initialized created order
  have clear := Root.clear_before_solve solved (by rw [clock]; exact proof.clear)
  have pass := Root.traverse id g s facts map entry.head entry.level
  obtain ⟨recorded,survey⟩ := Root.collected pass empty clear stored inferred collected
  obtain ⟨_,levels,steps⟩ := recorded clear
  obtain ⟨jobs,filed⟩ := steps [] initial
  rw [← levels] at tree'
  have geom := Ports.collected plan length collected
  have shape : Shape start paths := by
    refine ⟨tree',?_,geom.filters,?_⟩
    · intro k hit
      obtain ⟨_,found,_⟩ := survey.attached k hit
      exact (List.getElem?_eq_some_iff.mp found).choose
    · rintro i j ⟨p,read,hit⟩
      exact geom.readers i p read j hit
  obtain ⟨valid,prior⟩ := filed.frontier shape
  obtain ⟨_,done,yes⟩ := root_inputs valid prior stored inferred params required tree space
  cases Result.ok_injective (done.symm.trans solved)
  obtain ⟨_,needs,result,meaning,spec⟩ := yes (by rw [clock];exact proof.clear)
  cases Result.ok_injective (result.symm.trans rows)
  have visits := Root.ports valid prior.toTables survey
  exact ⟨graphAt start paths,needs,valid,visits,meaning,spec⟩

theorem published_rows {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
    {map : overlay.Map} {id : graph.Instance} {m t : budget.Meter} {b : Bool}
    {e : exposure.Exposure} {a : graph.Algorithm}
    (run : exposure.derive g s facts map (some id) b m = .ok (e,t))
    (complete : e.complete = true)
    (stored : g.bodies.val[id.val]? = some a) (inferred : a.kind = .Inferred)
    {spell : graph.Name → KatLang.Ident} {wired : KatLang.Algorithm}
    (source : Rows.Decodes e g id spell wired)
    (entry : Ownership.Starts s id)
    (order : Forest (physical g s)) :
    ∃ gate, exposure.rows.Exposure.gate e g id = .ok gate ∧
      GateReport g s facts map id e spell wired gate := by
  obtain ⟨⟨v,_,params,decoded⟩,_,_,_⟩ := source.fields stored inferred
  cases required : Cardinality.required v.val
  case false =>
    obtain ⟨_,proof⟩ := derived run complete
    obtain ⟨_,_,final,_,_,_,_,rows,_⟩ := proof.actual
    have saved := Result.ok_injective (rows.symm.trans (Rows.unnecessary final stored params required))
    have ready := omitted stored params saved
    rw [ite_eq_right (by rw [required]; exact Bool.false_ne_true)] at ready
    refine ⟨.Ready,ready,?_⟩
    simp only [GateReport,saved]
    exact ⟨a,v,stored,inferred,params,.inl ⟨required,trivial⟩⟩
  obtain ⟨ps,tree⟩ := Rows.flattened decoded
  have space := Rows.fits decoded tree
  obtain ⟨d,needs,valid,visits,meaning,spec⟩ :=
    network_rows run complete stored inferred params required tree space entry order
  cases saved : e.rows with
  | none =>
    rw [saved] at spec
    have whole := omitted stored params saved
    rw [ite_eq_left required] at whole
    refine ⟨.Whole a.parameters,whole,?_⟩
    simp only [GateReport,saved]
    refine ⟨a,v,stored,inferred,params,.inr ⟨required,rfl,?_,ps,d,
      tree,valid,visits,Rows.paired visits.table source stored inferred,?_⟩⟩
    · simp [KatLang.rootRowGate?,KatLang.RootRowInputs.firstRequiring?,
        KatLang.RootRowInputs.firstRequiring?.go]
    intro j slot read n mem reach
    have yes := (meaning j n).mpr ⟨slot,read,reach⟩
    have occurs : n ∈ Rows.inOrder (Patterns.binders ps) (needs j) := List.mem_filter.mpr ⟨mem,yes⟩
    rw [spec j (List.getElem?_eq_some_iff.mp read).choose] at occurs
    contradiction
  | some r =>
    rw [saved] at spec
    obtain ⟨now,requirements,ns,first⟩ := spec
    obtain ⟨each,names,gate,canonical⟩ := Rows.before e stored saved now visits.table source
      params tree requirements first
    refine ⟨.Before r.first,gate,?_⟩
    simp only [GateReport,saved]
    exact ⟨trivial,a,v,ps,stored,inferred,params,required,tree,d,valid,visits,
      each,names,ns,needs,meaning,requirements,first,canonical⟩

theorem published_gate {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
    {map : overlay.Map} {id : graph.Instance} {m t : budget.Meter} {b : Bool}
    {e : exposure.Exposure} {r : exposure.rows.RowInputs}
    (run : exposure.derive g s facts map (some id) b m = .ok (e,t))
    (complete : e.complete = true) (saved : e.rows = some r)
    {spell : graph.Name → KatLang.Ident} {wired : KatLang.Algorithm}
    (source : Rows.Decodes e g id spell wired)
    (entry : Ownership.Starts s id)
    (order : Forest (physical g s)) :
    exposure.rows.Exposure.gate e g id = .ok (.Before r.first) ∧
    RowEvidence g s facts map id e r spell wired := by
  obtain ⟨_,proof⟩ := derived run complete
  obtain ⟨new,start,final,created,collected,solved,_,rows,_,clock⟩ := proof.actual
  obtain ⟨a,stored,inferred,requires⟩ := Rows.saved_head (rows.trans (congrArg Result.ok saved))
  obtain ⟨_,answer,report⟩ := published_rows run complete stored inferred source entry order
  simp only [GateReport,saved] at report
  exact ⟨answer.trans (congrArg Result.ok report.1),report.2⟩

end RustM4.Access
