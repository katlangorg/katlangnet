import Proofs.M4.SourceSheetMovesWalk

/-! Publishing a one-output level. No new container is required for
the empty open list. The second bundle may be reused or appended. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

variable {id : graph.Instance} {x : graph.Algorithm}

structure Single (b : graph.Graph) (id : graph.Instance) (x : graph.Algorithm) (n : graph.Node) :
    Prop where
  read : b.bodies.val[id.val]? = some x
  valid : Host.Bounds.Body b b.bodies.val.length x
  opens : Bundle b x.opens []
  out : Bundle b x.output [n]
  low : n.val < b.nodes.val.length

structure Published (b : graph.Graph) (id : graph.Instance) (x : graph.Algorithm)
    (m : overlay.Map) (g h : graph.Graph) : Prop where
  growth : Growth g h 1 1
  nodes : h.nodes = g.nodes
  here : ∃ t, h.bodies.val[id.val]? = some {x with output := t} ∧
    Carried b h (dest m) x.output t
  other : ∀ j : graph.Instance, id ≠ j → h.bodies.val[j.val]? = g.bodies.val[j.val]?

theorem publish_edges (now : g.bodies.val[id.val]? = some x)
    (valid : Host.Bounds.Body b b.bodies.val.length x)
    (opens : Bundle b x.opens []) (out_ : Bundle b x.output [n]) (low : n.val < b.nodes.val.length)
    (st : Stored b g m) (run : overlay.Map.publish m g id = .ok h) :
    Published b id x m g h := by
  rw [overlay.Map.publish,(Admit.body_iff ..).mpr now,bind_ok] at run
  obtain ⟨⟨r,d⟩,op,run⟩ := returned run
  obtain ⟨rfl,drop⟩ := (bundle (kept_row st.under.rows opens) (by simp) op).fixed (by simp)
  subst d
  obtain ⟨⟨t,z⟩,out,run⟩ := returned run
  have row := bundle (kept_row st.under.rows out_) (by
    simp only [List.mem_singleton,forall_eq]
    exact st.dest_lt low) out
  obtain ⟨⟨y,back⟩,edit,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨get,eq⟩ := SourceImage.PropertyOwners.slotOf edit
  cases Option.some.inj (get.symm.trans (row.bodies ▸ now : z.bodies.val[id.val]? = some x))
  have stable := Access.Placement.Stable.edit edit {x with output := t} rfl
  subst back
  obtain ⟨lt,atA⟩ := List.getElem?_eq_some_iff.mp get
  have update : Growth z (Lowering.put z id {x with output := t}) 0 0 := by
    refine ⟨⟨stable,List.prefix_rfl,List.prefix_rfl,?_⟩,List.prefix_rfl,rfl,rfl,
      by simp [nodeUnits,Lowering.put,RustM3.write_val],
      by simp [linkUnits,Lowering.put],
      by simp [cells,Lowering.put,RustM3.write_val],?_⟩
    · simp only [Lowering.put,RustM3.write_val,List.map_set]
      rw [show ({x with output := t} : graph.Algorithm).identity = x.identity from rfl,← atA]
      have low : id.val < (z.bodies.val.map graph.Algorithm.identity).length := by simpa using lt
      rw [← List.getElem_map graph.Algorithm.identity (h := low),List.set_getElem_self]
    constructor
    · intro a hit new
      simp only [Lowering.put,RustM3.write_val] at hit
      cases (List.mem_or_eq_of_mem_set hit).resolve_left new
      have valid := (st.under.trans row.growth.under).body valid
      obtain ⟨_,read,_⟩ := row.moved
      simp only [Lowering.put,RustM3.write_val,List.length_set]
      exact ⟨valid.1,(List.getElem?_eq_some_iff.mp read).choose,valid.2.2⟩
    · intros; contradiction
    · intros; contradiction
    · intros; contradiction
    · intros; contradiction
  refine ⟨row.growth.trans update,row.nodes,⟨t,?_,[n],out_,row.moved,fun fixed =>
    (row.fixed fixed).1⟩,?_⟩
  · simp only [Lowering.put,RustM3.write_val,List.getElem?_set_self lt]
  intro j ne
  simp only [Lowering.put,RustM3.write_val,List.getElem?_set_ne
    (show id.val ≠ j.val from fun e => ne (UScalar.eq_of_val_eq e)),row.bodies]

theorem publish (one : Single b id x n) (now : g.bodies.val[id.val]? = some x)
    (st : Stored b g m) (run : overlay.Map.publish m g id = .ok h) :
    Published b id x m g h :=
  publish_edges now one.valid one.opens one.out one.low st run

end RustM4.Sheet.SourceSheetMoves
