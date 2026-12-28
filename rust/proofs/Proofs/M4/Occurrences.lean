import Proofs.M4.Assemble

namespace RustM4.Equations

open Aeneas.Std katlang_kernel Ownership RustM2

variable {s : signature.Selection} {k : signature.Key} {e : signature.Equation}
variable {g : graph.Graph} {env : scope.Scopes} {f : «structure».Facts}
variable {m : overlay.Map} {id : graph.Instance}

inductive Across (g : graph.Graph) (env : scope.Scopes) (f : «structure».Facts)
    (m : overlay.Map) (id : graph.Instance) :
    signature.Selection → budget.Meter → Vec graph.Node → List scope.Row →
    signature.Selection → budget.Meter → Vec graph.Node → Prop where
  | nil {s c v} : Across g env f m id s c v [] s c v
  | cons {r : scope.Row} {rs s c v p role a b d u z w} :
      overlay.Map.at m r.value = .ok p →
      signature.roles.References.row_role ⟨env,f,m⟩ g id p.detected = .ok role →
      signature.roles.Selection.walk s g ⟨env,f,m⟩ (p.detected,role) v c = .ok (a,b,d) →
      Across g env f m id a d b rs u z w →
      Across g env f m id s c v (r::rs) u z w

theorem rows {l rows a b c u w z} (level : scope.Scopes.level env id = .ok l)
    (i : Usize) (pos : l.written.val.drop i.val = rows)
    (order : Across g env f m id a c b rows u z w) :
    signature.equations.Selection.references_loop0 a g env f m id c b i = .ok (u,z,w) := by
  induction order generalizing i with
  | nil =>
    have last := List.drop_eq_nil_iff.mp pos
    rw [signature.equations.Selection.references_loop0,level,bind_ok]
    simp [fetch,List.getElem?_eq_none last]
  | @cons r rs s c v p role x y _ _ _ _ location kind walk _ ih =>
    have here : l.written.val[i.val]? = some r := by
      simpa [List.getElem?_drop] using congrArg (fun xs => xs[(0 : Nat)]?) pos
    have step := RustM3.add_val i 1#usize (by
      have := (List.getElem?_eq_some_iff.mp here).choose.trans_le l.written.property
      simp
      omega)
    rw [signature.equations.Selection.references_loop0,level,bind_ok]
    simp [fetch,here,lift,location,kind,walk]
    exact ih _ (by simpa [step] using congrArg (fun xs => xs.drop 1) pos)

theorem references {l body} {a : signature.Selection} {order clock after}
    (read : graph.Graph.body g id = .ok body) (ordinary : body.assignment = none)
    (key : signature.System.key a.system id = .ok (some k))
    (level : scope.Scopes.level env id = .ok l)
    (walk : Across g env f m id s clock (alloc.vec.Vec.new _) l.written.val a after order)
    (stored : a.system.equations.val[k.val]? = some e) (initial : e.reads.val = [])
    (safe : ∀ i ∈ order.val, Keyed a.system i) (size : id.val < a.system.rows.val.length) :
    ∃ z, signature.equations.Selection.references s g env f m id clock =
        .ok ({a with system := z},after) ∧
      z.rows.val[id.val]? = some order ∧
      ∃ w, z = {w with rows := RustM3.write w.rows id order} ∧
        Written a.system w k e (assemble a.system.signatures.val a.system.uses.val order.val []) := by
  obtain ⟨t,run,ok,len,get⟩ := Ownership.empty Unit
  have table : Table t [] := by
    intro i p _
    simpa using get i (slot p) ()
  have outer := rows level 0#usize (by simp) walk
  have first : Rest (α := graph.Node) ⟨alloc.vec.Vec.deref order,0⟩ order.val := by simp [Rest]
  obtain ⟨w,called,actual⟩ := collect first stored ok table
    (by simp [len]) (by simp [initial]) safe
  have slot : id.val < w.rows.val.length := by simpa [actual.2.2.1] using size
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice (Vec graph.Node)) w.rows.slice id =
      .ok (w.rows.val[id.val]?,w.rows.slice.set_opt id) := RustM3.update _ _
  refine ⟨{w with rows := RustM3.write w.rows id order},?_,?_,w,rfl,actual⟩
  · simp [signature.equations.Selection.references,signature.equations.projected,read,ordinary,
      key,run,outer,core.slice.Slice.iter,
      called,lift,alloc.vec.Vec.deref_mut,edit,List.getElem?_eq_getElem slot,RustM3.write]
  simp [RustM3.write_val,slot]

end RustM4.Equations
