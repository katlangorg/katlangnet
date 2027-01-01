import Proofs.M4.SourceSheetMovesSeries

/-! Address-wide transport for rewriting. The node map only follows
new destinations on the selected order. A retained detector origin
may already have a different destination before rewriting starts. -/

namespace RustM4.Sheet.SourceSheetMoves.Pages

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open signature (Selection)
open rewrite (Rewrites)

variable {s : scope.Scopes} {sel : Selection} {w w' : Rewrites} {id : graph.Instance}
  {meter clock : budget.Meter} {l : scope.Level} {x : graph.Algorithm}
variable {f : «structure».Facts} {vs : alloc.vec.Vec graph.Node} {p : graph.Patterns}
  {ids : List graph.Instance}

open SourceImage.Discovery (Job)

abbrev Live (sel : Selection) (n : graph.Node) := Seen sel sel.system.order.val n

def Still (b : graph.Graph) (sel : Selection) (n : graph.Node) :=
  Live sel n → ∃ e, b.nodes.val[n.val]? = some e ∧
    (Flat e.term ∨ ∃ k, e.term = .Parameter k)

def Reused (b : graph.Graph) (sel : Selection) (r : graph.Rows) :=
  ∀ xs, Bundle b r xs → ∀ n ∈ xs, Still b sel n

inductive Port (b : graph.Graph) (sel : Selection) : Job → graph.Rows → Prop where
  | body {i : graph.Instance} {x} : i ∈ sel.system.order.val →
      b.bodies.val[i.val]? = some x → Port b sel (.body i) x.output
  | call {i : graph.Node} {e c r} : Live sel i → b.nodes.val[i.val]? = some e →
      e.term = .Call c r → Port b sel (.row i) r

/-- Restrictions on the *input* graph, including unreachable edges.
Only containers with a changing child require a unique publisher. -/
structure Layout (b : graph.Graph) (sel : Selection) : Prop where
  owner : ∀ r, ¬Reused b sel r → ∃! j, Port b sel j r
  bodies : ∀ (i : graph.Instance) x, b.bodies.val[i.val]? = some x →
    Reused b sel x.opens ∧ (i ∉ sel.system.order.val → Reused b sel x.output)
  nodes : ∀ (i : graph.Node) e, b.nodes.val[i.val]? = some e → ¬Live sel i →
    (∀ n r, e.term = .Call n r → Still b sel n ∧ Reused b sel r) ∧
    (∀ n p, e.term = .Spread n p → Still b sel n)

abbrev Executed (b : graph.Graph) (m : overlay.Map) (sel : Selection)
    (h : graph.Graph) (u : overlay.Map) := Series b b m sel sel.system.order.val h u

noncomputable def node (sel : Selection) (u : overlay.Map) (n : graph.Node) :=
  open Classical in if Live sel n then dest u n else n

theorem node_live (live : Live sel n) : node sel u n = dest u n := by
  simp [node,live]

theorem node_still (pass : Executed b m sel h u) (fixed : Still b sel n) : node sel u n = n := by
  by_cases mem : Live sel n
  · rw [node_live mem]
    obtain ⟨_,get,flat⟩ := fixed mem
    obtain ⟨i,hit,here⟩ := mem
    exact (pass.done i hit).names _ here _ get flat
  simp [node,mem]

theorem copy (plan : Schedule b s sel f) (pass : Executed b m sel h u) (live : Live sel n) :
    Copy b h (node sel u) n (node sel u n) := by
  rw [node_live live]
  obtain ⟨i,hit,mem⟩ := live
  exact ((pass.done i hit).copies _ mem).later (Growth.refl _) fun _ child =>
    node_live ⟨i,hit,(plan.page _ hit).closed _ mem _ child⟩

theorem record (plan : Schedule b s sel f) (pass : Executed b m sel h u)
    (hit : id ∈ sel.system.order.val) (get : b.bodies.val[id.val]? = some x) :
    ∃ y, h.bodies.val[id.val]? = some y ∧ Header b h id x y ∧
      Carried b h (node sel u) x.output y.output := by
  obtain ⟨y,atY,header,ns,old,row,fixed⟩ := (pass.done id hit).record _ get
  obtain ⟨_,n,_,one,_,mem,_⟩ := (plan.page id hit).body
  cases Option.some.inj (get.symm.trans one.read)
  cases same_row old one.out
  have eq := node_live (u := u) (n := n) (sel := sel) ⟨id,hit,mem⟩
  refine ⟨y,atY,header,[n],old,?_,?_⟩
  · simpa only [List.map_singleton,eq] using row
  · exact fun same => fixed (by simpa only [List.forall_mem_singleton,eq] using same)

private theorem sends {p} (plan : Schedule b s sel f) (pass : Executed b m sel h u)
    (at_ : Port b sel p r) :
    ∃ t, port h (node sel u) p = some t ∧ Carried b h (node sel u) r t := by
  cases at_ with
  | body hit get =>
    obtain ⟨y,read,_,row⟩ := record plan pass hit get
    exact ⟨_,by simp [port,read],row⟩
  | call live get form =>
    obtain ⟨x,y,atX,atY,_,_,shape⟩ := copy plan pass live
    cases Option.some.inj (atX.symm.trans get)
    rw [form] at shape
    obtain ⟨t,eq,row⟩ := shape
    exact ⟨t,by simp [port,atY,eq],row⟩

noncomputable def row (b h : graph.Graph) (sel : Selection) (u : overlay.Map)
    (r : graph.Rows) : graph.Rows := by
  classical
  exact if live : ¬Reused b sel r ∧ ∃ j, Port b sel j r then
    (port h (node sel u) live.2.choose).getD r else r

theorem row_fixed (h : graph.Graph) (u : overlay.Map) (reuse : Reused b sel r) :
    row b h sel u r = r := by simp [row,reuse]

theorem row_live {p} (pass : Executed b m sel h u) (layout : Layout b sel)
    (at_ : Port b sel p r) (delivered : port h (node sel u) p = some t)
    (moved : Carried b h (node sel u) r t) : row b h sel u r = t := by
  by_cases reuse : Reused b sel r
  · rw [row_fixed _ _ reuse]
    obtain ⟨ns,old,_,fixed⟩ := moved
    exact (fixed fun _ mem => node_still pass (reuse _ old _ mem)).symm
  have hit : ¬Reused b sel r ∧ ∃ j, Port b sel j r := ⟨reuse,p,at_⟩
  have eq := (layout.owner r reuse).unique hit.2.choose_spec at_
  simp only [row,dite_eq_left hit,eq,delivered,Option.getD_some]

theorem rows (plan : Schedule b s sel f) (pass : Executed b m sel h u)
    (layout : Layout b sel) (old : Bundle b r xs) :
    Bundle h (row b h sel u r) (xs.map (node sel u)) := by
  by_cases reuse : Reused b sel r
  · rw [row_fixed _ _ reuse,List.map_congr_left (show ∀ n ∈ xs, node sel u n = _root_.id n
      from fun _ mem => node_still pass (reuse _ old _ mem)),List.map_id]
    exact kept_row pass.growth.rows old
  obtain ⟨_,at_,_⟩ := layout.owner _ reuse
  obtain ⟨t,read,moved⟩ := sends plan pass at_
  rw [row_live pass layout at_ read moved]
  obtain ⟨ys,before,after,_⟩ := moved
  cases same_row old before
  exact after

end RustM4.Sheet.SourceSheetMoves.Pages
