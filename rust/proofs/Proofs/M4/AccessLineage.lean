import Proofs.M4.LoadedScopes
import Proofs.M4.AccessRecords

/-! Follow every level through settlement and signature completion.
The exposure pass reads these exact parent links on the identified
graph. Newly allocated slots are initialized without a parent. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM3.Projection

structure Lineage (s t : scope.Scopes) (g : graph.Graph) : Prop where
  placement : t.levels.val.map Ownership.Settlement.position =
    s.levels.val.map Ownership.Settlement.position ++
      List.replicate (g.bodies.val.length - s.levels.val.length)
        (Ownership.Settlement.position Ownership.vacant)
  /-- Admission may replace the node vector. Completion sized these
  slots against its own input, before admission. -/
  sites : ∃ n, t.sites.val = s.sites.val ++ List.replicate n none

variable {s t : scope.Scopes} {g : graph.Graph}

theorem Lineage.length (h : Lineage s t g) :
    t.levels.val.length = max s.levels.val.length g.bodies.val.length := by
  have eq := congrArg List.length h.placement
  simp only [List.length_map,List.length_append,List.length_replicate] at eq
  omega

theorem Lineage.order (h : Lineage s t g) {d} (old : Ownership.Ranked s d) :
    Ownership.Ranked t d := by
  constructor
  intro i l read p parent
  have atI := congrArg (fun ls : List scope.Level => ls[i.val]?) h.placement
  simp only [List.getElem?_map,read,Option.map_some] at atI
  by_cases earlier : i.val < s.levels.val.length
  · rw [List.getElem?_append_left (by simpa using earlier),List.getElem?_map] at atI
    obtain ⟨prior,get,eq⟩ := Option.map_eq_some_iff.mp atI.symm
    obtain ⟨inside,less⟩ := old.link _ _ get p ((congrArg scope.Level.parent eq).trans parent)
    exact ⟨by rw [h.length]; omega,less⟩
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  rw [h.length] at bound
  rw [List.getElem?_append_right (by simp; omega),List.length_map,
    List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),List.getElem_replicate] at atI
  have off : l.parent = none := congrArg scope.Level.parent (Option.some.inj atI)
  cases off.symm.trans parent

private theorem traced {l b} (pass : passes l = .ok b) (ok : Eligible b) :
    ∃ start, scope.build l.program l.prelude l.root = .ok start ∧ Lineage start b.scopes b.program := by
  obtain ⟨_,start,_,_,_,before,result,_,_,_,_,_,build,_,_,_,_,_,_,_,_,scopes,
    _,_,_,_,resolution,_,_,_,_,_,_,_,index,_⟩ := (Applied.join pass ok).route
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := resolution.stages
  have history := Ownership.Settlement.tracks settle
  rw [scopes] at history
  refine ⟨start,build,⟨?_,?_⟩⟩
  · rw [Ownership.completed_levels index,List.map_append,List.map_replicate,
      history.levels,history.length]
  rw [Ownership.completed_sites index,history.sites]
  exact ⟨_,rfl⟩

/-- Every visible admission, including a refusal, has an initial builder
and this whole-table placement. No termination hypothesis is used. -/
theorem lineage {text cap profile ops policy inputs a v}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) :
    ∃ l start, acquire text a.document profile ops policy inputs = .ok l ∧
      scope.build l.program l.prelude l.root = .ok start ∧ Lineage start a.scopes a.program := by
  obtain ⟨_,_,l,b,_,_,_,load,pass,ok,pub,root,_,_,_,checked⟩ := source_entry call verdict
  obtain ⟨start,built,parents⟩ := traced pass ok
  have levels : a.scopes = b.scopes := by
    obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
    rw [eq]
  obtain ⟨_,shape,_⟩ := admission_gate checked
  refine ⟨l,start,load,built,?_⟩
  rw [levels,shape]
  exact ⟨parents.placement,parents.sites⟩

/-- Sufficient local source facts, with no supplied scope tables, ranks,
parent chains, row interpretation or physical graph. -/
theorem construction {text cap profile ops policy inputs a id}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (root : a.root = some id) (ok : Eligible a) :
    Layout a.program a.scopes ∧
    (∀ l, acquire text a.document profile ops policy inputs = .ok l →
      Ownership.Traversable l.program l.prelude l.root →
      l.program.bodies.val.length ≤ a.program.bodies.val.length →
      Placement.Hoisting a.program a.scopes → Forest (physical a.program a.scopes)) ∧
    ∃ b, a.program.bodies.val[id.val]? = some b ∧
      ∀ r, a.exposure.rows = some r → Rows.Current r id b ∧
        ∃ xs ns, a.program.rows.val[b.output.val]? = some xs ∧
          xs.val.length = r.names.val.length ∧ Rows.First (r.names.val.map (·.val)) r.first.val ns := by
  obtain ⟨layout,rows⟩ := records call root ok
  refine ⟨layout,?_,rows⟩
  intro l load bounds grow form
  have room : ¬Loading.Over text inputs := by
    intro over
    cases (Route.refused_root call over).hidden.symm.trans root
  have present := (Route.entry call room).2.2.2.mpr ⟨ok,by rw [root]; rfl⟩
  obtain ⟨v,verdict⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨_,_,read,built,parents⟩ := lineage call verdict
  cases Result.ok_injective (read.symm.trans load)
  obtain ⟨_,_,_,size,_,rank⟩ := Ownership.built_table bounds built
  exact Placement.lexical layout form (by rw [parents.length,size,Nat.max_eq_right grow])
    (parents.order rank)

end RustM4.Access
