import Proofs.M4.SourceSheetAnswersParser
import Proofs.M4.SourceSheetAnswersSites
import Proofs.M4.SourceFreshNodes
import Proofs.M4.SourcePreludePlacement
import Proofs.M4.AbsentCoverage

/-! Transfer the physical call bound through acquisition. Calls introduced
by assignment lowering have a block as their target. This keeps the
argument independent of unused raw scopes. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open Lowering
open Configured.Absent (Routed Growth)
open ParserRoom

variable {g h : graph.Graph} {t : Text} {d : raw.Document} {p : Parsed} {l : Loaded}
  {term : graph.Term} {n : graph.Node} {ns : List graph.Node}

private def Accounted (ns : List graph.Node) (g : graph.Graph) (term : graph.Term) :=
  ∀ n r, term = .Call n r → n ∈ ns ∨
    ∃ e i, g.nodes.val[n.val]? = some e ∧ e.term = .Block i

private def Covered (ns : List graph.Node) (g : graph.Graph) :=
  ∀ e ∈ g.nodes.val, Accounted ns g e.term

private theorem Covered.same (ok : Covered ns g) (eq : h.nodes = g.nodes) : Covered ns h := by
  unfold Covered Accounted
  rw [eq]
  exact ok

private theorem Covered.names (ok : Covered ns g) (names : graph.Names) :
    Covered ns {g with names} := ok

private theorem Covered.edit {i a back} (ok : Covered ns g)
    (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm) : Covered ns (back x) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact ok

private theorem slot {b k} (call : graph.Graph.slot g k = .ok (b,h)) : h.nodes = g.nodes := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

private theorem Covered.slot {b k} (ok : Covered ns g) (call : graph.Graph.slot g k = .ok (b,h)) :
    Covered ns h := ok.same (SourceSheetAnswers.slot call)

private theorem Covered.zero {k} (ok : Covered ns g) (step : Routed g h 0 k) : Covered ns h := by
  have bound := step.fits
  have more := step.adds.bodies
  unfold Configured.Absent.size at bound
  apply ok.same
  apply alloc.vec.Vec.ext
  apply List.ext_getElem?
  intro i
  by_cases low : i < g.nodes.val.length
  · rw [step.adds.preserved _ _ (List.getElem?_eq_getElem low),List.getElem?_eq_getElem low]
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

private theorem pushed (call : graph.Graph.expression g term none = .ok (n,h)) :
    Keeps g.nodes.val h.nodes.val := by
  unfold graph.Graph.expression at call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact Keeps.append _ (Host.pushedAny push)

private theorem Covered.insert (ok : Covered ns g)
    (call : graph.Graph.expression g term none = .ok (n,h)) (fresh : Accounted ns g term) :
    Covered ns h ∧ (∃ e, h.nodes.val[n.val]? = some e ∧ e.term = term) ∧
      n.val < h.nodes.val.length := by
  have old := pushed call
  unfold graph.Graph.expression at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have update := Host.pushedAny push
  refine ⟨?_,⟨⟨term,none,none⟩,?_,rfl⟩,show g.nodes.val.length < v.val.length by simp [update]⟩
  · intro e mem a r eq
    change e ∈ v.val at mem
    rw [update,List.mem_append,List.mem_singleton] at mem
    have known : Accounted ns g e.term := by
      rcases mem with mem|rfl
      · exact ok e mem
      exact fresh
    rcases known a r eq with hit|⟨x,i,read,kind⟩
    · exact .inl hit
    exact .inr ⟨_,i,old _ _ read,kind⟩
  simp [update]

variable {r : lower.Region} {owner : graph.Instance} {src : graph.Property} {tree : raw.Tree}

private theorem projections {it : Cursor raw.Pattern} {xs sigId} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src t g sigId = .ok h)
    (ok : Covered ns g) : Covered ns h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,helper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨output,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨binding,_⟩,editHelper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,argsRow,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,result,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    obtain allocated := (ok.names names).slot helper
    obtain ⟨read,_,active⟩ := allocated.insert value (by intro _ _ he; cases he)
    have outputAt := read.zero (Routed.single bundle active).1
    have boundHelper := outputAt.edit editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
    obtain ⟨block,fn,_⟩ := (boundHelper.slot projection).insert callee (by intro _ _ he; cases he)
    obtain ⟨input,_,live⟩ := block.insert arg (by intro _ _ he; cases he)
    have add := (Routed.single argsRow live).1
    obtain ⟨_,at_,eq⟩ := fn
    have kept := add.adds.preserved _ _ ((pushed arg) _ _ at_)
    obtain ⟨invoked,_,placed⟩ := (input.zero add).insert invoke (by
      intro n r tag
      cases tag
      exact .inr ⟨_,_,kept,eq⟩)
    have ready := invoked.zero (Routed.single result placed).1
    have done := ready.edit editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)}
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (done.zero (Growth.declared stored))

private theorem assignment {ps : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src ps t g = .ok h)
    (ok : Covered ns g) : Covered ns h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  exact projections (it := ⟨⟨ps,0⟩,0#usize⟩) (xs := ps.val)
    (rest_start _) (by simp) call (ok.zero (Growth.unpack setup))

private theorem branches {it : Iter raw.Clause} {xs family} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g family = .ok h)
    (ok : Covered ns g) : Covered ns h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons c tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨a,_⟩,branch,call⟩ := returned call
    obtain ⟨⟨b,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    have first := ok.edit branch {a with kind := .Branch}
    exact ih more call (first.edit group {b with arms})

private theorem family {cs} (call : lower.Region.family r owner cs t g = .ok h)
    (ok : Covered ns g) : Covered ns h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨arms,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have put := ok.edit edit {a with kind := .Written, parameters, arms}
      exact (put.names names).zero (Growth.declared stored)
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,group,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have made := branches (rest_start _) group (ok.slot slot)
    exact (made.names names).zero (Growth.declared stored)

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner t tree g = .ok h)
    (ok : Covered ns g) : Covered ns h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons d ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact ih more call ((ok.names names).zero (Growth.declared stored))
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := (ok.names names).edit edit {a with assignment := some (.Holder row)}
      exact ih more call (assignment enter (hold.zero (Growth.declared stored)))
    | Clauses =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,group,call⟩ := returned call
        exact ih more call (family group ok)

private theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r t tree it g = .ok h)
    (ok : Covered ns g) : Covered ns h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons s ss ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (members (iterates s.declarations) step ok)


private theorem document (first : graph.Graph.empty = .ok g)
    (budget : Budget 0#usize g t d) (run : lower.append 0#usize t d g = .ok (baseOf 0#usize g,h))
    (all : ∀ e ∈ d.tree.nodes.val, ∀ n r, e.form = .Call n r → n ∈ ns) : Covered ns h := by
  obtain ⟨_,start,index,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans first)
  have zero := (offsets first).nodes
  obtain ⟨x,_,data,_,_,_,_,_,_,_,_,_,sizes,pass⟩ := initial_keep index budget.tables budget.slots
  rw [pass] at run
  obtain ⟨_,decls,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  apply owners rest (by simp [enumerated]) decls
  intro e mem n r form
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have high := (List.getElem?_eq_some_iff.mp get).1
  rw [sizes.nodes,zero,Nat.zero_add] at high
  obtain ⟨_,hit,image,_⟩ := data.nodes _ _ (List.getElem?_eq_getElem high)
  change x.nodes.val[g.nodes.val.length + i]? = some _ at hit
  rw [zero,Nat.zero_add] at hit
  cases Option.some.inj (hit.symm.trans get)
  rw [form] at image
  generalize he : d.tree.nodes.val[i].form = term at image
  cases image with
  | @call a b _ _ edge _ =>
    have eq : n = a := UScalar.eq_of_val_eq (by
      change n.val = g.nodes.val.length + a.val at edge
      simpa [zero] using edge)
    exact .inl (eq.symm ▸ all _ (List.getElem_mem high) _ _ he)

/-- The bound concerns all stored calls with a read as their target. -/
theorem callBound (o : Opening) :
    ∃ ns : List graph.Node, ns.length ≤ ParserCalls.calls o.p.worksheet ∧
      ∀ e ∈ o.l.program.nodes.val, ∀ n r k, e.term = .Call n r →
        Reads o.l.program n k → n ∈ ns := by
  obtain ⟨d,read,got,_⟩ := o.entry.acquired
  obtain ⟨ns,size,all⟩ := ParserCalls.targets o.entry.input read
  obtain ⟨_,_,again,first,budget,_⟩ := Meter.parser_storage o.t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (SourceImage.allocation_room read) blank_fits)
  obtain ⟨safe,limit⟩ := Configured.Absent.indexed stage blank_fits read (Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,recovery⟩ := Configured.Absent.loaded stage safe limit .Native ordinary
  cases Result.ok_injective (actual.symm.trans got)
  have before := document first budget stage.appended all
  have after := before.same (slot recovery |>.trans (SourceAdmission.source_prelude_placement stage.install).1)
  refine ⟨ns,size,?_⟩
  rintro e mem n r k term ⟨x,get,read⟩
  rcases after e mem n r term with hit|⟨_,_,at_,block⟩
  · exact hit
  cases Option.some.inj (get.symm.trans at_)
  cases read.symm.trans block

end RustM4.Sheet.SourceSheetAnswers
