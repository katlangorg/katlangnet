import Proofs.M4.SourceScheduledChecksQuery
import Proofs.M4.SourceScheduledChecksJudge
import Proofs.M4.SourceScheduledChecksSaved

/-! Addresses shared by the collector, the clause reader and the checks
on completed programs. The bounds depend on the validated graph, before
the collector adds a reader or the clause walk starts. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n k : Nat} {Q : graph.Node → Prop}

theorem View.dot_low (v : View p g s f) {x : graph.Node} {e : graph.Expression}
    {m k a o b} (read : g.nodes.val[x.val]? = some e) (eq : e.term = .Dot m k a o b) :
    m.val < g.nodes.val.length ∧ b.val < g.nodes.val.length ∧
      ∀ r ∈ o, r.val < g.rows.val.length := by
  have term := v.terms e (List.mem_of_getElem? read)
  rw [eq] at term
  cases term with
  | ordinary t => exact ⟨t.1,t.2.2.1,t.2.2.2⟩

theorem View.block_low (v : View p g s f) {x : graph.Node} {e : graph.Expression}
    {i : graph.Instance} (read : g.nodes.val[x.val]? = some e) (eq : e.term = .Block i) :
    i.val < p.bodies.val.length := by
  have term := v.terms e (List.mem_of_getElem? read)
  rw [eq] at term
  cases term with
  | ordinary t => exact v.count ▸ t

/-- A task of a traversal: an expression and the slot that reads it. -/
def Queued (Q : graph.Node → Prop) (F : Access.Flow) (x : graph.Node × exposure.Slot) : Prop :=
  Q x.1 ∧ x.2.val < F.sets.val.length

theorem moved {α : Type} {P R : α → Prop} {m : Nat} {x : walk.Pending α}
    (h : SourceScheduledSettlement.Stack P m x) (imp : ∀ y, P y → R y) :
    SourceScheduledSettlement.Stack R m x := ⟨h.fits,h.size,fun y hit => imp y (h.all y hit)⟩

theorem carried {m : Nat} {x : walk.Pending (graph.Node × exposure.Slot)}
    (h : SourceScheduledSettlement.Stack (Queued Q F) m x)
    (le : F.sets.val.length ≤ T.sets.val.length) :
    SourceScheduledSettlement.Stack (Queued Q T) m x :=
  moved h fun _ ok => ⟨ok.1,ok.2.trans_le le⟩

/-- No stored list is longer than `k`. -/
structure Narrow (g : graph.Graph) (k : Nat) : Prop where
  rows : ∀ v ∈ g.rows.val, v.val.length ≤ k
  links : ∀ v ∈ g.links.val, v.val.length ≤ k
  arms : ∀ x ∈ g.bodies.val, x.arms.val.length ≤ k

def Stored (g : graph.Graph) (x : graph.Node) : Prop := x.val < g.nodes.val.length

theorem View.row_read (v : View p g s f) (thin : Narrow g k) {r : graph.Rows}
    (low : r.val < g.rows.val.length) :
    ∃ xs, g.rows.val[r.val]? = some xs ∧ xs.val.length ≤ k ∧ ∀ x ∈ xs.val, Stored g x :=
  have read := List.getElem?_eq_getElem low
  ⟨_,read,thin.rows _ (List.mem_of_getElem? read),v.rows _ (List.mem_of_getElem? read)⟩

private theorem argued {xs : List graph.Node} {x : Address} (hit : x ∈ arguments xs) :
    x.1 ∈ xs := by
  obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
  exact List.fst_mem_of_mem_zipIdx mem

/-- The written parts of a stored term are stored. -/
theorem Mapped.children_listed (v : Mapped p g s f map) (thin : Narrow g k) {e : graph.Term}
    (low : Host.Storage.TermAddress g g.bodies.val.length e) :
    ∃ xs, children g e = some xs ∧ xs.length ≤ k + 2 ∧ ∀ x ∈ xs, Stored g x.1 := by
  cases low with
  | hole => exact ⟨[],rfl,by simp,by simp⟩
  | @grace x side other at_ => exact ⟨_,rfl,by simp,by simpa [tagged] using (show Stored g x from at_)⟩
  | ordinary t =>
    cases e
    case Hole => cases t
    case Grace => cases t
    case Number | Text | Boolean | Empty | Read | Parameter | Block =>
      exact ⟨[],rfl,by simp,by simp⟩
    case Unary a x | Spread x a =>
      exact ⟨_,rfl,by simp,by simpa [tagged] using (show Stored g x from t)⟩
    case Binary =>
      refine ⟨_,rfl,by simp,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,tagged]
      rintro x (rfl | rfl)
      exacts [t.1,t.2]
    case Capture r | List r =>
      obtain ⟨xs,read,long,all⟩ := v.row_read thin t
      refine ⟨_,by simp [children,read]; rfl,by simp; omega,?_⟩
      intro x hit
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
      exact all y mem
    case Call m r =>
      obtain ⟨xs,read,long,all⟩ := v.row_read thin t.2
      refine ⟨_,by simp [children,read]; rfl,by simp [arguments]; omega,?_⟩
      intro x hit
      rcases List.mem_cons.mp hit with rfl | more
      · exact t.1
      · exact all _ (argued more)
    case Select m r =>
      obtain ⟨xs,read,long,all⟩ := v.row_read thin t.2
      refine ⟨_,by simp [children,read]; rfl,by simp; omega,?_⟩
      intro x hit
      rcases List.mem_cons.mp hit with rfl | more
      · exact t.1
      · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp more
        exact all y mem
    case Dot m q o r b =>
      cases r with
      | none =>
        refine ⟨_,rfl,by simp,?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false,tagged]
        rintro x (rfl | rfl)
        exacts [t.1,t.2.2.1]
      | some r =>
        obtain ⟨xs,read,long,all⟩ := v.row_read thin (t.2.2.2 r rfl)
        refine ⟨_,by simp [children,read]; rfl,by simp [arguments]; omega,?_⟩
        intro x hit
        rcases List.mem_cons.mp hit with rfl | more
        · exact t.1
        rcases List.mem_cons.mp more with rfl | last
        · exact t.2.2.1
        · exact all _ (argued last)
    case Comparison m r =>
      have read := List.getElem?_eq_getElem t.2
      have mem := List.mem_of_getElem? read
      have long := thin.links _ mem
      refine ⟨_,by simp [children,read]; rfl,by simp; omega,?_⟩
      intro x hit
      rcases List.mem_cons.mp hit with rfl | more
      · exact t.1
      · obtain ⟨y,here,rfl⟩ := List.mem_map.mp more
        exact v.chains _ mem y here

/-- The list that a term writes. -/
def rowed : graph.Term → Option graph.Rows
  | .Capture r | .List r | .Call _ r | .Select _ r | .Dot _ _ _ (some r) _ => some r
  | _ => none

/-- What holds of every child holds of the written list. -/
theorem row_own {e : graph.Term} {r : graph.Rows} (eq : rowed e = some r)
    {ys : alloc.vec.Vec graph.Node} (read : g.rows.val[r.val]? = some ys)
    (own : ∀ xs, children g e = some xs → ∀ x ∈ xs, Q x.1) : ∀ x ∈ ys.val, Q x := by
  intro x hit
  have args : ∃ a ∈ arguments ys.val, a.1 = x := by
    obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp hit
    exact ⟨(ys.val[i],.inl i),List.mem_map.mpr ⟨(ys.val[i],i),
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem low),rfl⟩,rfl⟩
  cases e <;> simp only [rowed,reduceCtorEq] at eq
  case Capture | List =>
    cases Option.some.inj eq
    exact own (ys.val.map (tagged .Item)) (by simp [children,read]) (tagged .Item x)
      (List.mem_map_of_mem hit)
  case Select m _ =>
    cases Option.some.inj eq
    exact own (tagged .Selected m :: ys.val.map (tagged .Selector)) (by simp [children,read])
      (tagged .Selector x) (List.mem_cons_of_mem _ (List.mem_map_of_mem hit))
  case Call m _ =>
    cases Option.some.inj eq
    obtain ⟨a,mem,rfl⟩ := args
    exact own (tagged .Callee m :: arguments ys.val) (by simp [children,read]) a
      (List.mem_cons_of_mem _ mem)
  case Dot m _ _ o b =>
    cases o with
    | none => cases eq
    | some r =>
      cases Option.some.inj eq
      obtain ⟨a,mem,rfl⟩ := args
      exact own (tagged .Receiver m :: tagged .Fallback b :: arguments ys.val)
        (by simp [children,read]) a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))

end RustM4.Configured.SourceScheduledChecks

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel RustM2 Ownership Access

variable {p g q : graph.Graph} {s : scope.Scopes} {l : Loaded} {a b : Analysis}
  {d : materialization.Deferred} {r : reports.Reports} {f : Access.Flow} {paths : Site}

/-- The unpaid entries of the collection fit into an address. The bound
`k` holds for every stored list. Each unit of work that is left can add at
most `k+2` tasks and 4096 entries, each body at most `7*k+5` entries. -/
def Roomy : Prop :=
  ∀ l a b, Stood l a b → ∃ k, Narrow b.program k ∧ (k + 2) * left b.meter + 1 ≤ Usize.max ∧
    4 * b.program.bodies.val.length + due b.meter +
      (7 * k + 5) * b.scopes.order.val.length < Usize.max

/-- The state after validation has every address that the collection reads. -/
theorem Covered.mapped (h : Covered l a b d g s) : Mapped a.program g s b.facts b.map := by
  have facts := h.facts
  have view := h.view
  have sized := h.toMeasured.toStamped.sized
  have stamp := Placement.identity_stamp h.stamped
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨nodes,_,_,_⟩ := slots
  have levels : s.levels.val.length = g.bodies.val.length :=
    view.ground.levels.trans view.count.symm
  have layout : Access.Layout g s := ⟨levels.ge,sized.members⟩
  obtain ⟨_,_,stored,size⟩ := construct layout
  exact {view with
    names := stamp.stable.names.trans facts.stable.names
    places := facts.places.trans (by rw [nodes])
    origins := facts.origins
    routes := fun q hit m eq => by
      have low := facts.routes q hit m eq
      rwa [facts.stable.members] at low
    recovered := facts.recovered
    spare := facts.answers
    wide := by rw [← stored]; exact size
    chains := sized.arena.operands}

end RustM4.Configured.SourceScheduledChecks
