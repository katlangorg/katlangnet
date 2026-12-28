import Proofs.M4.Namespace
import Proofs.M4.OfferTable

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Node} {f : Facts}
variable {c : Changes} {h : graph.Node} {ns : List graph.Node} {w : walk.Pending graph.Node}

theorem navigate (valid : Addressed g f) (aligned : Aligned s.properties) (known : Indexed g s)
    (ok : Published g f) (edges : ∀ j ∈ ns, ∃ m, Segment g j m) (stack : Stack w ns)
    (room : c.dependencies.val.length + ns.length ≤ Usize.max) (x : Open) :
    ∃ answer u d, opens.Facts.target_loop w f g s c x = .ok (answer,u,d) ∧
      Edges g s f ns x answer u ∧ Addressed g u ∧ u.offered = f.offered ∧
      u.summaries = f.summaries ∧
      d.changed = c.changed ∧ d.dependencies.val.length ≤ c.dependencies.val.length + ns.length := by
  induction ns generalizing w c x f with
  | nil =>
    exact ⟨x,f,c,by rw [opens.Facts.target_loop];simp [stack.nil],.stop,valid,rfl,rfl,rfl,by simp⟩
  | cons n rest ih =>
    obtain ⟨m,edge⟩ := edges n (by simp)
    obtain ⟨v,pop,work⟩ := stack.pop
    obtain ⟨y,step,interpret,bound⟩ := member_step valid aligned known ok edge x
    simp only [List.length_cons] at room
    obtain ⟨z,d,observe,updated,changed,spent⟩ := normalize (c := c) bound (by omega)
    have inRange : n.val < f.references.val.length := by
      obtain ⟨e,_,_,_,read,_⟩ := edge
      rw [valid.sites]
      exact (List.getElem?_eq_some_iff.mp read).choose
    have read := List.getElem?_eq_getElem inRange
    have mark := marked (f := f) (n := n) read z
    obtain ⟨out,u,d',run,after,ready,held,same,flag,size⟩ :=
      ih (c := d) (mark.addressed valid) (ok.keep mark.offers)
        (fun j mem => edges j (List.mem_cons_of_mem _ mem)) work (by omega) z
    refine ⟨out,u,d',?_,.next edge interpret updated mark after,ready,held.trans mark.offers,
      same,flag.trans changed,by simp only [List.length_cons]; omega⟩
    rw [opens.Facts.target_loop]
    simp [pop,step,observe,at_site (n := n) (f := f) read,run]

theorem target (valid : Addressed g f) (aligned : Aligned s.properties) (known : Indexed g s)
    (ok : Published g f) (path : Path g n h ns)
    (room : c.dependencies.val.length + ns.length + 1 ≤ Usize.max) :
    ∃ answer u d, opens.Facts.target f g s n c = .ok (answer,u,d) ∧
      Target g s f n answer u ∧ Addressed g u ∧ u.offered = f.offered ∧ u.summaries = f.summaries ∧
      d.changed = c.changed ∧ d.dependencies.val.length ≤ c.dependencies.val.length + ns.length + 1 := by
  obtain ⟨w,init,empty⟩ := Stack.fresh graph.Node
  obtain ⟨z,get,pending⟩ := unwind path empty (by simp;omega)
  simp only [List.append_nil] at pending
  obtain ⟨⟨e,atH,_⟩,edges⟩ := path.ordered
  have inside : h.val < f.references.val.length := by
    rw [valid.sites]
    exact (List.getElem?_eq_some_iff.mp atH).choose
  have read := List.getElem?_eq_getElem inside
  obtain ⟨x,first,interpret,bound⟩ := head_step valid atH read
  obtain ⟨y,b,observe,updated,changed,used⟩ := normalize (c := c) bound (by omega)
  have mark := marked (n := h) (f := f) read y
  obtain ⟨out,u,d,run,after,ready,held,same,flag,size⟩ :=
    navigate (c := b) (mark.addressed valid) aligned known (ok.keep mark.offers) edges pending
      (by omega) y
  refine ⟨out,u,d,?_,⟨h,ns,e,_,x,y,_,path,atH,read,interpret,updated,mark,after⟩,
    ready,held.trans mark.offers,same,flag.trans changed,by omega⟩
  simp [opens.Facts.target,opens.Facts.path,init,get,first,observe,at_site (n := h) (f := f) read,run]

end RustM4.Lookup
