import Proofs.M4.DiscoverQueue
import Proofs.M4.FlagDirective

/-! A directive is opaque to discovery, including the arity, recovered
text, nonliteral and runtime cases. A site is stored in each case.
Non-directives descend into a block or start an operand cursor. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel modules.discover RustM2 Ownership Configured.Absent

variable {g : graph.Graph} {s : Scan} {xs : List Job} {n : graph.Node}
  {e : graph.Expression} {r : graph.Rows}

private theorem classify (links : Edges g) (allowed : Bool)
    (inside : r.val < g.rows.val.length) :
    ∃ choice, form g r allowed = .ok choice := by
  obtain ⟨ns,get⟩ := element inside
  have access : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref ns) := by
    simp [graph.Graph.bundle_items,fetch,get]
  cases allowed
  · exact ⟨_,rfl⟩
  simp only [form,↓reduceIte,graph.Graph.only,access,bind_ok]
  split
  · simp only [fetch,deref_val,bind_ok]
    cases first : ns.val[(0#usize).val]? with
    | none => simp
    | some arg =>
      obtain ⟨x,found⟩ := element (links.rows _ (List.mem_of_getElem? get) arg
        (List.mem_of_getElem? first))
      simp only [bind_ok,(Admit.expr_iff ..).mpr found]
      cases x.term
      case Text _ flag => cases flag <;> exact ⟨_,rfl⟩
      all_goals exact ⟨_,rfl⟩
  simp

private theorem argument (links : Edges g) {d : graph.Name}
    (read : g.nodes.val[n.val]? = some e)
    (load : modules.directive g d n = .ok (some r)) : r.val < g.rows.val.length := by
  rw [modules.directive,(Admit.expr_iff ..).mpr read,bind_ok] at load
  cases eq : e.term <;> simp [eq] at load
  case Call f args =>
    obtain ⟨u,_,tail⟩ := returned load
    cases shape : u.term <;> simp [shape] at tail
    split at tail <;> simp at tail
    subst r
    obtain ⟨_,order,_⟩ := node_links links read
    rw [eq,children] at order
    obtain ⟨_,get,_⟩ := Option.map_eq_some_iff.mp order
    exact (List.getElem?_eq_some_iff.mp get).choose

theorem register (links : Edges g) (c : Context) (read : g.nodes.val[n.val]? = some e)
    (load : modules.directive g s.directive n = .ok (some r))
    (room : s.sites.val.length < Usize.max) :
    ∃ v, Scan.row s g n c = .ok {s with sites := v} ∧
      v.val.length = s.sites.val.length + 1 := by
  obtain ⟨f,choice⟩ := classify links c.allowed (argument links read load)
  obtain ⟨v,put,size⟩ := RustM2.push s.sites ⟨n,e.site,c.holder,c.branch,f,c.level⟩ room
  exact ⟨v,by simp [Scan.row,(Admit.expr_iff ..).mpr read,load,choice,put],by simp [size]⟩

def nested (n : graph.Node) : graph.Term → Job
  | .Block b => .body b
  | _ => .rest n 0#usize

theorem descend (c : Context) (read : g.nodes.val[n.val]? = some e)
    (skip : modules.directive g s.directive n = .ok none)
    (h : Holds s.work xs) (room : xs.length < Usize.max) :
    Scheduled s (nested n e.term :: xs) (Scan.row s g n c) := by
  simp only [Scan.row,(Admit.expr_iff ..).mpr read,skip,bind_ok]
  obtain ⟨q,put,stack⟩ := h.push (.Children n c 0#usize) room
  cases e.term
  case Block b =>
    let d : Context := {c with holder := none, level := core.num.Usize.saturating_add c.level 1#usize}
    obtain ⟨p,body,ok⟩ := h.push (.Body b d) room
    unfold d at body
    exact ⟨p,by simp [Context.with,Context.below,lift,body],ok⟩
  all_goals exact ⟨q,by rw [put,bind_ok],stack⟩

end RustM4.SourceImage.Discovery
