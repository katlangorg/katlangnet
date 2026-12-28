import Relations.M4.Targets
import Proofs.M4.SearchOffers

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Node} {f t : Facts}
variable {h : graph.Node} {ns : List graph.Node} {x : Open} {r : Reference}

theorem head_step (valid : Addressed g f)
    {e : graph.Expression} (node : g.nodes.val[n.val]? = some e)
    (location : f.references.val[n.val]? = some r) :
    ∃ x, opens.Facts.open_head f g n = .ok x ∧ head g n e.term r.resolution = some x ∧
      ∀ i, x = .Provider i → i.val < f.summaries.val.length := by
  have reference : Facts.reference f n = .ok r := by simp [Facts.reference,fetch,location]
  simp only [opens.Facts.open_head,(Admit.expr_iff g _ _).mpr node,bind_ok]
  cases kind : e.term <;> try solve | simp [head]
  · simp only [reference,bind_ok]
    cases resolved : r.resolution <;> try solve | simp [head]
    rename_i m
    have read := List.getElem?_eq_getElem (valid.direct _ _ _ location resolved)
    have get := (Admit.property_iff g m _).mpr read
    simp [get,head,read,valid.member _ _ read]
  · exact ⟨_,rfl,rfl,by intro i eq; cases eq; exact valid.block _ _ _ node kind⟩

def stamp (f : Facts) (n : graph.Node) (r : Reference) : Facts :=
  {f with references := RustM3.write f.references n r}

theorem at_site (location : f.references.val[n.val]? = some r) :
    Facts.at f n = .ok (r,stamp f n) := by
  have update : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Reference) f.references.slice n =
      .ok (f.references.val[n.val]?,f.references.slice.set_opt n) := RustM3.update _ _
  simp [Facts.at,lift,alloc.vec.Vec.deref_mut,update,location]
  rfl

theorem marked (location : f.references.val[n.val]? = some r) (x : Open) :
    Stamped f n x (stamp f n {r with «open» := x}) :=
  ⟨⟨r,location,RustM3.write_val ..⟩,rfl⟩

theorem Stamped.addressed (mark : Stamped f n x t) (valid : Addressed g f) : Addressed g t := by
  obtain ⟨r,old,set⟩ := mark.before
  have same : t.summaries = f.summaries := by rw [mark.frame]
  refine ⟨by simp [set,valid.sites],?_,?_,?_⟩
  · rw [same]
    exact valid.block
  · rw [same]
    exact valid.member
  intro j u m atNode selected
  rw [set] at atNode
  by_cases eq : n.val = j.val
  · have bound := (List.getElem?_eq_some_iff.mp old).choose
    rw [←eq] at atNode
    simp [bound] at atNode
    subst u
    exact valid.direct _ _ _ old selected
  simp [eq] at atNode
  exact valid.direct _ _ _ atNode selected

theorem Stamped.offers (mark : Stamped f n x t) : t.offered = f.offered := by
  rw [mark.frame]

theorem Path.ordered (path : Path g n h ns) :
    (∃ e, g.nodes.val[h.val]? = some e ∧ standalone e.term = true) ∧
    ∀ j ∈ ns, ∃ m, Segment g j m := by
  induction path with
  | beginAt read first => exact ⟨⟨_,read,first⟩,by simp⟩
  | next _ read edge ih =>
    refine ⟨ih.1,fun j mem => ?_⟩
    rcases List.mem_append.mp mem with prior | last
    · exact ih.2 _ prior
    simp at last
    subst j
    exact ⟨_,_,_,_,_,read,edge⟩

theorem unwind {w : walk.Pending graph.Node} {ts : List graph.Node}
    (path : Path g n h ns) (stack : Stack w ts)
    (room : ns.length + ts.length ≤ Usize.max) :
    ∃ z, opens.Facts.path_loop g w n = .ok (h,z) ∧ Stack z (ns ++ ts) := by
  induction path generalizing w ts with
  | @beginAt n e read first =>
    refine ⟨w,?_,stack⟩
    rw [opens.Facts.path_loop,(Admit.expr_iff g _ _).mpr read,bind_ok]
    cases kind : e.term <;> try rfl
    rename_i _ _ _ args _
    cases args <;> simp [kind,standalone] at first; rfl
  | @next h r xs n e _ _ _ _ atN edge ih =>
    simp at room
    obtain ⟨v,push,work⟩ := Stack.push stack n (by omega)
    obtain ⟨z,run,ok⟩ := ih work (by simp;omega)
    refine ⟨z,?_,by simpa using ok⟩
    rw [opens.Facts.path_loop]
    simp [(Admit.expr_iff g _ _).mpr atN,edge,push,run]

end RustM4.Lookup
