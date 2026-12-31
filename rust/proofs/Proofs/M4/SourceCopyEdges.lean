import Proofs.M4.SourceCopyPool

/-! A dot stores one fallback. Discovery ignores the edge. For
copying, reserve a visit to the fallback and to each direct child
of the fallback, as long as those children are leaves. -/

namespace RustM4.Clauses.CopyWalk.Pool

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceAdmission.SourceBranches.Expansion

def edges (g : graph.Graph) (n : graph.Node) : List Ownership.Address :=
  ((g.nodes.val[n.val]?).bind fun e => Ownership.children g e.term).getD []

def down (g : graph.Graph) (n : graph.Node) := (edges g n).map Prod.fst

def spare (g : graph.Graph) : Ownership.Address → List graph.Node
  | (n,.inr .Fallback) => n :: down g n
  | _ => []

def extra (g : graph.Graph) : Job → List graph.Node
  | .row n => (edges g n).flatMap (spare g)
  | _ => []

def roots (g : graph.Graph) (b : graph.Instance) :=
  match g.bodies.val[b.val]? with
  | none => []
  | some a => (contents g a).flatMap nodes

variable {g : graph.Graph}

def Short (g : graph.Graph) (es : List Ownership.Address) :=
  ∀ n, (n,.inr .Fallback) ∈ es → (down g n).flatMap (down g) = []

private theorem one (a : Ownership.Address) (small : Short g [a]) :
    ([a.1] ++ (spare g a).flatMap (down g)).Perm
      ((target a).flatMap nodes ++ spare g a) := by
  obtain ⟨n,k|p⟩ := a
  · exact .refl _
  cases p <;> try exact List.Perm.refl _
  simp [SourceImage.Discovery.target,spare,small n List.mem_cons_self]

private theorem paid_edges (es : List Ownership.Address) (small : Short g es) :
    (es.map Prod.fst ++ (es.flatMap (spare g)).flatMap (down g)).Perm
      ((es.flatMap target).flatMap nodes ++ es.flatMap (spare g)) := by
  induction es with
  | nil => exact .refl _
  | cons a es ih =>
    have first := one (g := g) a (by
      intro n h
      exact small n (List.mem_cons.mpr (.inl (List.mem_singleton.mp h))))
    have rest := ih (fun n h => small n (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,List.map_cons,List.flatMap_append]
    exact (exchange [a.1] _ _ _).trans ((List.Perm.append first rest).trans (exchange ..))

theorem written_pays {r : Record} (item : Written g r)
    (small : ∀ n ∈ nodes r.head, Short g (edges g n)) :
    Pays (roots g) (down g) (extra g) r := by
  cases item with
  | @body b a get =>
    simp [Pays,bodies,nodes,extra,roots,get]
  | @row n e es get order =>
    have eq : edges g n = es := by simp [edges,get,order]
    have head : (expression n es e.term).head = .row n := by cases e.term <;> rfl
    rw [head] at small
    have ok := small n List.mem_cons_self
    rw [eq] at ok
    have rows : (expression n es e.term).below.flatMap nodes = (es.flatMap target).flatMap nodes := by
      cases h : e.term <;> try rfl
      rw [h] at order
      simp only [Ownership.children,Option.some.injEq] at order
      rw [←order]
      rfl
    have step : down g n = es.map Prod.fst := by rw [down,eq]
    simpa only [Pays,head,rows,bodies,nodes,extra,eq,List.flatMap_nil,List.flatMap_cons,
      List.nil_append,List.singleton_append,step] using paid_edges es ok

end RustM4.Clauses.CopyWalk.Pool
