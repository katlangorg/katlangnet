import Proofs.M4.SourceRecordingPasses
import Proofs.M4.SourceRecordingStamp
import Proofs.M4.SourceRecordingDepth
import Proofs.M4.SourceScheduleAccess
import Proofs.M4.SourceScheduledRewritingCarry

/-! The addresses that the publication reads. The facts name loaded expressions
only, and the admitted program reads the same ones. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Structural Ownership Schedule
open SourceScheduledSettlement (Held Ground Written Sound finishes)
open SourceScheduledRewriting (Under path_over)
open katlang_kernel.«structure» (Facts)

variable {p h : graph.Graph} {s z : scope.Scopes} {f : Facts} {m : overlay.Map} {n : graph.Node}
  {k : graph.Member} {c : signature.Selection} {i : graph.Instance}

/-- The admitted program `h` beside the loaded one and its facts. -/
structure Shown (p h : graph.Graph) (s : scope.Scopes) (f : Facts) : Prop where
  ground : Ground p s 302
  held : Held p f
  over : Under p h
  rows : ∀ b ∈ h.bodies.val, b.output.val < h.rows.val.length
  finite : ∀ x ∈ f.summaries.val, ∀ n, x.row = some n → Grounded h (.Expr n)
  layout : ∃ q d, Layout h q d ∧ d.nodes = Host.Storage.vertices h

private theorem Shown.located (v : Shown p h s f) (low : k.val < p.members.val.length) :
    Located h f k := by
  have read := List.getElem?_eq_getElem low
  refine ⟨_,by rw [v.over.stable.members]; exact read,?_⟩
  rw [v.held.summaries]
  exact v.ground.members _ (List.getElem_mem low)

private theorem Shown.names (v : Shown p h s f) {r : «structure».Reference}
    (hit : r ∈ f.references.val) : Names h f r := by
  intro k eq
  have good := (v.held.refers r hit).resolution
  refine v.located ?_
  cases form : r.resolution <;> rw [form] at eq good <;> cases eq <;> exact good

private theorem Shown.declared (v : Shown p h s f) {r : «structure».Reference}
    (hit : r ∈ f.references.val) (eq : r.route = .Declared k) : Located h f k := by
  have good := (v.held.refers r hit).route
  rw [eq] at good
  exact v.located good

private theorem Shown.reference (v : Shown p h s f) (low : n.val < p.nodes.val.length) :
    ∃ r ∈ f.references.val, f.references.val[n.val]? = some r := by
  rw [← v.held.references] at low
  exact ⟨_,List.getElem_mem low,List.getElem?_eq_getElem low⟩

private theorem Shown.below (v : Shown p h s f) (G : Grounded h (.Expr n)) :
    ∃ q d m, Layout h q d ∧ preflight.Part.Expr n ∈ d.nodes ∧ Below d (.Expr n) m := by
  obtain ⟨q,d,form,all⟩ := v.layout
  obtain ⟨m,low⟩ := G.height form all
  exact ⟨q,d,m,form,all ▸ (Host.Storage.within ..).mpr G.stored,low⟩

private theorem stored (at_ : Written p n) : n.val < p.nodes.val.length := by
  obtain ⟨_,read,_⟩ := at_.sound
  exact (List.getElem?_eq_some_iff.mp read).choose

/-- The head of a loaded path is a loaded expression. -/
private theorem Shown.head (v : Shown p h s f) (at_ : Written p n) {j}
    (run : «structure».queries.path_head h n = .ok j) : j.val < p.nodes.val.length := by
  obtain ⟨_,again,low⟩ := finishes (path_over v.over at_)
  cases Result.ok_injective (again.symm.trans run)
  exact stored low

private theorem Shown.receiver (v : Shown p h s f) (at_ : Written p n)
    (G : Grounded h (.Expr n)) : Receiver h f n := by
  obtain ⟨q,d,m,form,here,low⟩ := v.below G
  refine ⟨q,d,m,form,here,low,fun j e run _ => ?_⟩
  obtain ⟨r,_,read⟩ := v.reference (v.head at_ run)
  have own := v.held.references ▸ stored at_
  cases e.term <;> first | trivial | exact ⟨r,read,fun _ => own⟩

/-- A finite row of a summary starts a walk over stored references. -/
theorem Shown.runtime (v : Shown p h s f) (at_ : Written p n)
    (G : Grounded h (.Expr n)) : RuntimeRow h f n := by
  obtain ⟨q,d,m,form,here,low⟩ := v.below G
  exact ⟨q,d,m,form,here,low,fun _ _ run _ _ => v.held.references ▸ v.head at_ run,
    fun _ _ _ _ _ _ _ _ => v.held.references ▸ stored at_⟩

/-- The recovery index leads to stored members. -/
theorem Shown.recoveries (v : Shown p h s f) (table : Aligned f.recovered)
    (low : ∀ m ∈ f.recovered.entries.val, m.val < p.members.val.length) : Recoveries h f :=
  ⟨table,fun _ _ k entry => v.located (low k (SourceScheduledRewriting.entry_mem entry))⟩

/-- Every endpoint of a summary is a stored body. -/
theorem Shown.endpoints (v : Shown p h s f) : Endpoints f := by
  intro t hit b eq
  have good := (v.held.summed t hit).endpoint
  rw [eq] at good
  exact v.held.summaries ▸ good

/-- The rows of all held markers are stored with their references. -/
theorem Shown.markers (v : Shown p h s f) : MarkerRows h f := by
  intro i t own _ _ n row
  have mem := List.mem_of_getElem? own
  have at_ := (v.held.summed t mem).row n row
  have G := v.finite t mem n row
  obtain ⟨e,read,sound⟩ := at_.sound
  refine ⟨e,(Admit.expr_iff ..).mpr (v.over.read read),fun _ => ?_⟩
  obtain ⟨r,hit,ref⟩ := v.reference (stored at_)
  refine ⟨r,ref,⟨?_,fun j a b eq => ?_,fun j eq => ?_⟩,fun j b c x y eq => ?_⟩
  · unfold Identifies
    split
    · exact fun k way => v.declared hit way
    · exact v.names hit
  · rw [eq] at sound
    obtain ⟨r,hit,ref⟩ := v.reference (stored sound)
    exact ⟨r,ref,v.names hit⟩
  · rw [eq] at sound
    exact v.held.summaries ▸ sound
  have low : i.val < h.bodies.val.length := by
    rw [v.over.stable.fixed.length,← v.held.summaries]
    exact (List.getElem?_eq_some_iff.mp own).choose
  refine ⟨_,_,List.getElem?_eq_getElem low,
    ⟨_,List.getElem?_eq_getElem (v.rows _ (List.getElem_mem low)),rfl⟩,
    fun _ e' again j' b c x y eq' => ?_⟩
  cases Option.some.inj ((v.over.read read).symm.trans ((Admit.expr_iff ..).mp again))
  rw [eq'] at sound
  obtain ⟨_,es,read',parts,below,_⟩ := G.expr
  cases Option.some.inj ((v.over.read read).symm.trans read')
  refine v.receiver sound.1 (below (tagged .Receiver j') ?_)
  rw [eq'] at parts
  cases x with
  | none =>
    cases parts
    exact .head _
  | some =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp parts
    exact .head _

/-- An expression of the resolved program has a stored place and source. -/
private theorem Shown.address (v : Shown p h s f) {z : scope.Scopes} {c : Nat}
    (long : c ≤ h.nodes.val.length) (places : m.places.val.length = c)
    (origins : ∀ x ∈ m.places.val, ∀ n, x.origin = .Written n → n.val < p.nodes.val.length)
    (low : n.val < c) : Address h ⟨z,f,m⟩ n := by
  have source : ∀ i, Roles.written m n = some i → i.val < f.references.val.length := by
    intro i eq
    simp only [Roles.written,Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
    obtain ⟨x,read,eq⟩ := eq
    rw [v.held.references]
    refine origins x (List.mem_of_getElem? read) i ?_
    split at eq <;> cases eq
    assumption
  refine ⟨low.trans_le long,places ▸ low,source,fun k eq => ?_⟩
  simp only [Roles.member,Roles.observation,Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
  obtain ⟨e,_,r,⟨_,_,read⟩,eq⟩ := eq
  have hit := List.mem_of_getElem? read
  unfold Roles.declared at eq
  split at eq
  · refine v.names hit k ?_
    unfold Roles.selected
    exact eq
  · split at eq <;> cases eq
    exact v.declared hit (by assumption)
  · cases eq

/-- The operands that the selection listed. -/
theorem Shown.consults (v : Shown p h s f) {z : scope.Scopes} {g : graph.Graph}
    (nodes : g.nodes.val <+: h.nodes.val) (places : m.places.val.length = g.nodes.val.length)
    (origins : ∀ x ∈ m.places.val, ∀ n, x.origin = .Written n → n.val < p.nodes.val.length)
    (terms : ∀ e ∈ g.nodes.val, Host.Storage.TermAddress g g.bodies.val.length e.term)
    (low : n.val < g.nodes.val.length) : Consults h ⟨z,f,m⟩ n := by
  have at_ {n : graph.Node} : n.val < g.nodes.val.length → Address h ⟨z,f,m⟩ n :=
    v.address nodes.length_le places origins
  have read := List.getElem?_eq_getElem low
  refine ⟨_,prefix_read nodes read,?_⟩
  have term := terms _ (List.getElem_mem low)
  generalize (g.nodes.val[n.val]'low).term = e at term ⊢
  cases term with
  | ordinary ok =>
    cases e <;> try trivial
    · exact at_ low
    · exact at_ ok.1
    · exact ⟨at_ low,fun _ _ => at_ ok.2.2.1⟩
  | _ => trivial

end RustM4.Configured.SourceRecording
