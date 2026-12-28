import Proofs.M4.Generate
import Proofs.M4.Forwarding

namespace RustM4.Forwarding

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {m : overlay.Map} {id : graph.Rows} {xs : Vec graph.Node}
variable {b : graph.Capture} {w : rewrite.Builder}

theorem put (read : g.rows.val[id.val]? = some xs) (space : xs.val.length < Usize.max)
    (n : graph.Node) :
    ∃ h v, rewrite.put g id n = .ok h ∧ h.rows.val = g.rows.val.set id.val v ∧
      v.val = xs.val ++ [n] ∧ {h with rows := g.rows} = g := by
  obtain ⟨v,push,eq⟩ := RustM2.push xs n space
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice (Vec graph.Node)) g.rows.slice id =
      .ok (g.rows.val[id.val]?,g.rows.slice.set_opt id) := RustM3.update _ _
  refine ⟨{g with rows := RustM3.write g.rows id v},v,?_,RustM3.write_val _ _ _,eq,rfl⟩
  simp [rewrite.put,lift,alloc.vec.Vec.deref_mut,edit,read,push,RustM3.write]

theorem synthetic (paired : g.nodes.val.length = m.places.val.length)
    (room : g.nodes.val.length < Usize.max) (term : graph.Term) (n : graph.Name) :
    ∃ i h u, rewrite.generated g m term (.Forwarding n) = .ok (i,h,u) ∧
      Spread.Extension g h m u i ⟨term,none,none⟩ (.Forwarding n) := by
  obtain ⟨i,h,add,loc,items,preserved⟩ := Spread.generate (g := g) room term none
  obtain ⟨u,put,all,views⟩ := Spread.associate (m := m) (loc.trans paired) (by omega) (.Forwarding n)
  exact ⟨i,h,u,by simp [rewrite.generated,add,put],
    loc,loc.trans paired,items,all,preserved,views⟩

/-- A nested pattern that a body rebuilds from itself keeps its own
occurrences apart from the bindings which the enclosing owners supply. -/
def place (own : Bool) : Usize := if own then 1#usize else 0#usize

theorem absent {own : Bool} (index : Aligned w.source)
    (missing : Exact w.source b.name (place own) none)
    (g : graph.Graph) (m : overlay.Map) (parent : graph.Rows) :
    rewrite.Builder.emit w g m (.Bind b) own parent = .ok (w,g,m) := by
  have get := searchable index _ _ _ missing
  cases own <;> simp [place] at get <;> simp [rewrite.Builder.emit,get]

def expanded (own : Bool) : graph.Mode → graph.Mode → Bool
  | .Collecting,.Collecting => true
  | .Collecting,_ => own
  | _,_ => false

inductive Supplied (g : graph.Graph) (m : overlay.Map) (n : graph.Name) :
    Bool → graph.Node → graph.Graph → overlay.Map → Prop where
  | one {i h u} : Spread.Extension g h m u i ⟨.Parameter n,none,none⟩ (.Forwarding n) →
      Supplied g m n false i h u
  | openList {i h u j t v} :
      Spread.Extension g h m u i ⟨.Parameter n,none,none⟩ (.Forwarding n) →
      Spread.Extension h t u v j ⟨.Spread i none,none,none⟩ (.Forwarding n) →
      Supplied g m n true j t v

theorem emit {own : Bool} (index : Aligned w.source) {src}
    (resolved : Exact w.source b.name (place own) (some src))
    (paired : g.nodes.val.length = m.places.val.length) (room : g.nodes.val.length + 2 ≤ Usize.max)
    (read : g.rows.val[id.val]? = some xs) (space : xs.val.length < Usize.max) :
    ∃ i h u f v, rewrite.Builder.emit w g m (.Bind b) own id = .ok (w,f,u) ∧
      Supplied g m b.name (expanded own b.mode src.mode) i h u ∧
      f.rows.val = g.rows.val.set id.val v ∧ v.val = xs.val ++ [i] ∧
      {f with rows := h.rows} = h := by
  have found := searchable index _ _ _ resolved
  have lookup : (do
      let slot ← if own then .ok 1#usize else .ok 0#usize
      scope.Index.get w.source b.name slot : Result (Option rewrite.Source)) =
        .ok (some src) := by
    cases own <;> simpa [place] using found
  obtain ⟨i,h,u,gen,fst⟩ := synthetic (g := g) (m := m) paired (by omega) (.Parameter b.name) b.name
  have next := congrArg graph.Graph.rows fst.unchanged
  change h.rows = g.rows at next
  by_cases both : expanded own b.mode src.mode = true
  · have same : h.nodes.val.length = u.places.val.length := by
      simp [fst.expression,fst.origin,paired]
    obtain ⟨j,t,v,make,snd⟩ := synthetic (g := h) (m := u) same
      (by simp [fst.expression];omega) (.Spread i none) b.name
    have unchanged := congrArg graph.Graph.rows snd.unchanged
    change t.rows = h.rows at unchanged
    obtain ⟨f,y,store,all,items,other⟩ := put (g := t) (id := id)
      (by rw [unchanged,next]; exact read) space j
    rw [unchanged,next] at all
    rw [both]
    refine ⟨j,t,v,f,y,?_,.openList fst snd,all,items,other⟩
    cases own <;> cases dst : b.mode <;> cases mode : src.mode <;>
      simp [dst,mode,expanded] at both <;> simp at lookup <;>
      simp [rewrite.Builder.emit,lookup,gen,make,dst,mode,store]
  obtain ⟨f,y,store,all,items,other⟩ := put (g := h) (id := id) (by rw [next]; exact read) space i
  rw [next] at all
  rw [Bool.eq_false_iff.mpr both]
  refine ⟨i,h,u,f,y,?_,.one fst,all,items,other⟩
  cases own <;> cases dst : b.mode <;> cases mode : src.mode <;>
    simp [dst,mode,expanded] at both <;> simp at lookup <;>
    simp [rewrite.Builder.emit,lookup,gen,dst,mode,store]

end RustM4.Forwarding
