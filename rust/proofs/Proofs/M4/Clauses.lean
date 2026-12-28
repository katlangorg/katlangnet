import Proofs.M4.CoreTerms
import Proofs.M4.Reached
import Proofs.FromSource

/-! Discharge the M3 branch premise with an observation of the scopes
and signatures at the end of lowering. The path supplies syntax only.
In particular there is no argument giving either a list of Lean branches
or the result of the grouping decision. -/

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel RustM3 Lowering

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {g : graph.Graph}

theorem Declarations.hasGroup {owner ps ms i}
    (all : Declarations r t d.tree g owner ps ms) (mem : raw.Declaration.Clauses i ∈ ps) :
    ∃ m ∈ ms, Direct r t d.tree g owner (.Clauses i) m := by
  induction all with
  | nil => cases mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with eq|seen
    · cases eq
      exact ⟨_,by simp,first⟩
    obtain ⟨m,hit,link⟩ := ih seen
    exact ⟨m,List.mem_cons_of_mem _ hit,link⟩
  | assignment _ _ ih =>
    obtain ⟨m,hit,link⟩ := ih (by simpa using mem)
    exact ⟨m,List.mem_append_right _ hit,link⟩

theorem readGroup (link : Linked r t d g) (slots : SeparateUses r d.tree d.root) {tag a rest}
    (path : Reached d.tree (.declaration (.clauses tag a rest)))
    (domain : Domain t d (.branches (a::rest))) :
    ∃ bs, Projects r t d g tag (a::rest) bs := by
  obtain ⟨idx,b,x,get,mem,read⟩ := path
  obtain ⟨_,shells⟩ := link.shells
  obtain ⟨body,found,_⟩ := shells _ _ get
  obtain ⟨owner,edge⟩ := address ((List.getElem?_eq_some_iff.mp found).choose.trans_le g.bodies.property)
  have whereAt : g.bodies.val[owner.val]? = some body := by rwa [edge]
  have entered := link.members idx b get owner body edge whereAt
  cases read with
  | group lookup branches =>
    obtain ⟨m,has,dir⟩ := Declarations.hasGroup (d := d) entered mem
    cases dir with
    | group stored _ prop _ seen arms marked =>
      cases Option.some.inj (stored.symm.trans lookup)
      obtain ⟨bs,sees,pairs⟩ := translate link slots branches domain
        (slots.arms _ (List.mem_of_getElem? lookup)) _ arms.1
      exact ⟨bs,m,_,_,_,_,⟨prop,body,whereAt,has⟩,lookup,rfl,seen,arms,marked,sees,pairs⟩

theorem ordered (t : Units) (cap : Usize) (profile : reader.Profile) :
    ∃ d, parser.parse t cap profile = .ok d ∧
      ∀ {root tag a rest}, Storage.Corresponds d (some root) →
      Clauses.Within root (.declaration (.clauses tag a rest)) →
      Domain t d (.branches (a::rest)) →
      ∀ {r g}, Linked r t d g → SeparateUses r d.tree d.root →
        ∃ bs, Projects r t d g tag (a::rest) bs ∧
          Clauses.Produces tag.kind bs (KatLang.Algorithm.elaborateClauseGroup bs) := by
  obtain ⟨doc,read,law⟩ := Clauses.fromSource t cap profile
  refine ⟨doc,read,?_⟩
  intro root tag a rest start path domain r g links slots
  obtain ⟨bs,out⟩ := readGroup links slots (reached start path) domain
  refine ⟨bs,out,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,paired⟩ := out
  exact (law start path).2 (lower := Body r doc.tree g) paired

end RustM4.CoreView
