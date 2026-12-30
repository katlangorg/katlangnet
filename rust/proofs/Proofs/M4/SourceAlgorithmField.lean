import Proofs.M4.SourcePhysicalOrder

/-! Alias chains can land on a pending body. That handle must exist,
but its member row is empty and it is never an alias definition.
The retained owners of a lexical path are all selected bodies. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children Part)

def ChainPlace (g : graph.Graph) (i : graph.Node) (r : Network)
    (keep : graph.Instance → Bool) (j : graph.Instance) (p : Path) : Prop :=
  (∃ a, body g j = some a) ∧ Examined g i r (.Body j) ∧ KeptPath keep p

variable {g : graph.Graph} {i : graph.Node} {r : Network}
    {keep : graph.Instance → Bool} {j : graph.Instance} {p : Path}

theorem chain_start (active : Active g i (selected g r))
    (here : Regions.OpenAt (selected g r) (.Expr i) (.Body j)) (kept : KeptPath keep p) :
    ChainPlace g i r keep j p := by
  obtain ⟨_,read,_⟩ := active.direct _ here.1
  cases read with
  | body stored _ _ => exact ⟨⟨_,stored⟩,.inl here,kept⟩

private theorem next_member {k : graph.Instance} {n : graph.Name}
    (tables : Host.Storage.Addressed g g.bodies.val.length)
    (stored : ∃ a, body g j = some a) (hit : declared g j n = some k) :
    ∃ a, body g k = some a := by
  obtain ⟨a,get⟩ := stored
  obtain ⟨_,_,_,read,rfl⟩ := declared_member get hit
  exact ⟨_,List.getElem?_eq_getElem (tables.members _ (List.mem_of_getElem? read))⟩

private theorem next_block {e : graph.Expression} {h : graph.Node}
    (bounds : Remaining g) (get : g.nodes.val[h.val]? = some e) (shape : e.term = .Block j) :
    ∃ a, body g j = some a := by
  have term := bounds.terms e (List.mem_of_getElem? get)
  rw [shape] at term
  cases term with
  | ordinary ok =>
    have lt : j.val < g.bodies.val.length := ok
    exact ⟨_,List.getElem?_eq_getElem lt⟩

theorem algorithm_field {id v acc} {d : Diagram} {s : admission.order.Order} {R : Regions.Store}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (marks : Listing s keep) (vis : VisitNames g i r R keep)
    (targets : ∀ j t, target g j = some t → available g (.Body j) = true) :
    Field g s keep (ChainPlace g i r keep) := by
  have tables := facts.tables bounds
  have reach := vis.reach facts.parents bounds targets
  obtain ⟨aligned,rows⟩ := source_member_rows facts.parents tables scan
  have names {k} (seen : Examined g i r (.Body k)) : Declares g s.members k := by
    apply rows
    exact seen.imp_left fun here =>
      (source_part facts bounds layout start depth active nodes edges scan _).1.mpr here.2
  have owner {k} (onPath : keep k = true) :
      Regions.OpenAt (selected g r) (.Expr i) (.Body k) := by
    obtain ⟨q,hit,key⟩ := ((vis.listed k).mp onPath).1
    have eq : q = .Body k := by
      cases q <;> simp [Admit.Walk.stored,facts.parents] at key
      subst k
      rfl
    subst q
    have within : ∀ x, Reached (selected g r) (.Expr i) x → x ∈ (selected g r).nodes := by
      intro x trail
      induction trail with
      | here => exact active.start
      | next _ step ih =>
        obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
        exact active.closed _ ih e edge
    exact ⟨within _ hit,hit⟩
  refine ⟨marks,aligned,fun here => here.1,fun here => names here.2.1,?_,?_,?_,?_⟩
  · intro j p k q here tail
    have kept : KeptPath keep (k::q) :=
      fun x mem => here.2.2.extend (g := g) (i := j) x (tail.subset mem)
    have openAt := owner (kept k List.mem_cons_self)
    have stored := (chain_start active openAt kept).1
    refine ⟨names (.inl openAt),?_⟩
    intro n a decl
    exact ⟨next_member tables stored decl,(reach.member (.inl openAt) decl).1,kept⟩
  · intro j p n k here decl
    exact ⟨next_member tables here.1 decl,(reach.member here.2.1 decl).1,here.2.2.extend⟩
  · intro j p t h ns e k here tar path get shape
    exact ⟨next_block bounds get shape,(reach.block here.2.1 tar path get shape).1,here.2.2.extend⟩
  intro j p t here tar
  have atTarget := (vis.alias_target (here.2.1.live (targets j t tar)) tar).1
  obtain ⟨xs,fin,within,room,all⟩ := physical_order layout start depth nodes edges
  obtain ⟨h,ns,e,path,get,lt⟩ := spine_of_children (d := r) (g := g)
    (fun q mem => (edges q mem).1) fin within t (all _ atTarget.2)
  exact ⟨h,ns,e,path,get,lt.trans room⟩

end RustM4.SourceAdmission
