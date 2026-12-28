import Proofs.M4.RootReservation
import Proofs.M4.FromDocument
import Proofs.M4.Route

/-! Enter through the actual public document consumer. The distinguished
root address is unchanged by the empty arena. Its bodies start at zero,
but row and pattern list zero are reserved for the empty list. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

theorem start :
    ∃ g, graph.Graph.empty = .ok g ∧ Words.Indexed g.names ∧ Counted g ∧
      g.bodies.val = [] ∧ g.members.val = [] ∧ g.next_identity.val = 0 ∧
      g.rows.val.map (·.val) = [[]] ∧ g.patterns.val.map (·.val) = [[]] := by
  obtain ⟨rows,first,items⟩ := RustM2.push (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new graph.Node) (by simp;have := RustM2.room;omega)
  obtain ⟨ps,second,patterns⟩ := RustM2.push (alloc.vec.Vec.new _)
    (alloc.vec.Vec.new graph.Pattern) (by simp;have := RustM2.room;omega)
  let names : graph.Names := ⟨RustM3.Names.blank,alloc.vec.Vec.new _⟩
  let g : graph.Graph := ⟨alloc.vec.Vec.new _,0#usize,names,alloc.vec.Vec.new _,rows,
    alloc.vec.Vec.new _,ps,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  have nameAt : graph.Names.new = .ok names := by
    simp [graph.Names.new,catalog.Catalog.new,names,RustM3.Names.blank]
  exact ⟨g,by simp [graph.Graph.empty,nameAt,first,second,g],Words.Indexed.empty,
    by simp [Counted,g],rfl,rfl,rfl,by simp [g,items],by simp [g,patterns]⟩

theorem root_address {g : graph.Graph} (empty : g.bodies.val = []) (d : raw.Document) :
    lower.root (baseOf 0#usize g) d = .ok d.root := by
  obtain ⟨x,run,absent,values⟩ :=
    root d (r := baseOf 0#usize g) (fun b _ => by
      change (alloc.vec.Vec.len g.bodies).val + b.val ≤ Usize.max
      simp [empty,Usize.max,Usize.numBits]
      exact Nat.le_sub_one_of_lt b.hBounds)
  rw [run]
  cases eq : d.root with
  | none => rw [absent.mpr eq]
  | some i =>
    obtain ⟨j,same,edge⟩ := values i eq
    have e : j = i := UScalar.eq_of_val_eq (by simpa [Edge,baseOf,empty] using edge)
    rw [same,e]

theorem consumer {t cap profile ops policy inputs a d g h}
    (parsed : parser.parse t cap profile = .ok d)
    (initial : graph.Graph.empty = .ok g) (empty : g.bodies.val = [])
    (lowered : lower.append 0#usize t d g = .ok (baseOf 0#usize g,h))
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (ok : ¬ Loading.Over t inputs) :
    ∃ p v l, prelude.install h ops = .ok (p,v) ∧
      acquire t d profile ops policy inputs = .ok l ∧
      l.document = d ∧ l.root = d.root ∧ l.region = baseOf 0#usize g ∧ l.prelude = p ∧
      katlang_kernel.complete l = .ok a := by
  rw [Route.normal ok,parsed,bind_ok] at run
  obtain ⟨l,load,done⟩ := returned run
  have keep := load
  rw [acquire,initial,bind_ok,lowered,bind_ok] at load
  simp [root_address empty d] at load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨⟨p,v⟩,install,h⟩ := returned load
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  cases Result.ok_injective h
  exact ⟨p,v,_,install,keep,rfl,rfl,rfl,rfl,done⟩

end RustM4.Lowering

namespace RustM4

open Aeneas.Std katlang_kernel RustM3

theorem sourced_groups (t : Units) (cap : Usize) (profile : reader.Profile) :
    ∃ d g, parser.parse t cap profile = .ok d ∧ Spec Grammar.language t cap profile d ∧
      graph.Graph.empty = .ok g ∧
      (Lowering.Budget 0#usize g t d →
        ∃ h, lower.append 0#usize t d g = .ok (Lowering.baseOf 0#usize g,h) ∧
          lower.root (Lowering.baseOf 0#usize g) d = .ok d.root ∧
          (∀ {root tag a rest}, Storage.Corresponds d (some root) →
            Clauses.Within root (.declaration (.clauses tag a rest)) →
            CoreView.Domain t d (.branches (a::rest)) →
            CoreView.SeparateUses (Lowering.baseOf 0#usize g) d.tree d.root →
              ∃ bs, CoreView.Projects (Lowering.baseOf 0#usize g) t d h tag (a::rest) bs ∧
                Clauses.Produces tag.kind bs (KatLang.Algorithm.elaborateClauseGroup bs)) ∧
          ∀ ops policy inputs a, with_modules t cap profile ops policy inputs = .ok a →
            Loading.RootRefusal t cap inputs a ∨
            (¬ Loading.Over t inputs ∧ ∃ p v l, prelude.install h ops = .ok (p,v) ∧
              acquire t d profile ops policy inputs = .ok l ∧
              l.document = d ∧ l.root = d.root ∧ l.region = Lowering.baseOf 0#usize g ∧
              l.prelude = p ∧ katlang_kernel.complete l = .ok a)) := by
  obtain ⟨d,get,spec,law⟩ := clause_groups t cap profile
  obtain ⟨g,start,index,counts,empty,_⟩ := Lowering.start
  refine ⟨d,g,get,spec,start,?_⟩
  intro budget
  obtain ⟨h,run,_,clauses⟩ := law _ g index counts budget
  refine ⟨h,run,Lowering.root_address empty d,clauses,?_⟩
  intro ops policy inputs a result
  by_cases over : Loading.Over t inputs
  · exact .inl (Route.refused_root result over)
  exact .inr ⟨over,Lowering.consumer get start empty run result over⟩

end RustM4
