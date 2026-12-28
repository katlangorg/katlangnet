import Relations.M4.RoleSequence
import Proofs.M4.RoleWalk
import Proofs.M4.RowRole
import Proofs.M4.Occurrences

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature RustM2

variable {g : graph.Graph} {refs : References} {m : Inputs} {xs : List Read} {rs : List scope.Row}
variable {s : signature.Selection} {clock : budget.Meter} {o : Vec graph.Node} {out : List graph.Node}
variable {b : graph.Algorithm} {id : graph.Instance} {l : scope.Level} {k : Key} {eq : Equation}

theorem readings (rows : Uses g refs m id l out rs xs)
    (level : refs.scopes.levels.val[id.val]? = some l) (stored : g.bodies.val[id.val]? = some b)
    (body : Ownership.containsRows g b.output out) (a : Answers s g refs m)
    (funds : Funded m s.gates clock) (slots : Safe g s.system)
    (small : Small xs) (space : o.val.length + xs.length ≤ Usize.max) :
    ∃ t v u after, Equations.Across g refs.scopes refs.facts refs.map id s clock o rs
        {s with system := t, gates := u} after v ∧
      Weave g refs m s.system xs t ∧ v.val = o.val ++ xs.map Prod.fst ∧ Funded m u after := by
  induction rows generalizing s o clock with
  | none => exact ⟨s.system,o,s.gates,clock,.nil,.nil,by simp,funds⟩
  | @next r rs xs ys p e src ready read path _ ih =>
    have position : overlay.Map.at refs.map r.value = .ok p := by
      simp [overlay.Map.at,fetch,src]
    have role := row_role ready read level stored body
    have one : Small xs := fun n k h => small n k (List.mem_append_left _ h)
    have two : Small ys := fun n k h => small n k (List.mem_append_right _ h)
    rw [List.length_append] at space
    obtain ⟨u,w,gates,c,called,h,order,remaining⟩ := walk path a funds slots.1 (o := o) (by omega)
    have rest : Answers {s with system := u, gates := gates} g refs m := by
      rw [h.stable]
      exact a.reset _ _
    obtain ⟨t,v,tbl,spent,tail,next,more,paid⟩ := ih rest remaining (h.preserves slots one) two
      (o := w) (by simp [order];omega)
    exact ⟨t,v,tbl,spent,.cons position role called tail,h.append next,by simp [more,order],paid⟩

/-- Written rows determine the sequence of read occurrences independently
of the extracted stack. The supplies cache survives the whole traversal. -/
theorem fill (a : Answers s g refs m) (h : Reading g refs m s.system id k eq xs)
    (funds : Funded m s.gates clock) :
    ∃ z after, signature.equations.Selection.references s g refs.scopes refs.facts refs.map id clock =
        .ok (z,after) ∧ Filled g refs m s.system id k eq xs z.system ∧ Funded m z.gates after := by
  obtain ⟨b,l,out,stored,ordinary,level,rows,path⟩ := h.graphOK
  obtain ⟨t,v,_,_,run,ok,order,remaining⟩ := readings path level stored rows a funds h.slots h.small
    (o := alloc.vec.Vec.new _) (by simpa using h.space)
  have list : v.val = xs.map Prod.fst := by simpa using order
  have keyAt : signature.System.key t id = .ok (some k) := by
    rw [ok.stable]
    exact key_read h.head
  have lev : scope.Scopes.level refs.scopes id = .ok l := by simp [scope.Scopes.level,fetch,level]
  have present : t.equations.val[k.val]? = some eq := by rw [ok.stable];exact h.stored
  obtain ⟨z,call,atSlot,w,rfl,use,sign,_,r,record,collected,preserved⟩ :=
    Equations.references ((Admit.body_iff g _ _).mpr stored) ordinary keyAt lev run present
      h.empty (by rw [list];exact ok.readable h.slots h.small) (by rw [ok.stable];exact h.inside)
  have sig : t.signatures = s.system.signatures := by rw [ok.stable]
  have eqs : t.equations = s.system.equations := by rw [ok.stable]
  refine ⟨_,_,call,⟨?_,sign.trans sig,⟨v,atSlot,list⟩,⟨r,record,?_⟩,?_⟩,remaining⟩
  · change Weave g refs m s.system xs {s.system with uses := w.uses}
    rw [use,← ok.stable]
    exact ok
  · change r.val = Equations.assemble s.system.signatures.val w.uses.val _ _
    simpa [use,list,h.empty,sig] using collected
  · intro j ne
    simpa [eqs] using preserved j ne

end RustM4.Roles
