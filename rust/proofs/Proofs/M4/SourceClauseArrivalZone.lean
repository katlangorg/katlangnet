import Proofs.M4.SourceClauseArrivalArms

/-! A closed set of bodies and expressions. Only the family tasks
can lead to the bodies of conditional clauses in this set. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceAdmission SourceAdmission.SourceBranches
open SourceImage SourceImage.Discovery SourceSettling SourceLocating

structure Zone (g : graph.Graph) (B : graph.Instance → Prop) (N : graph.Node → Prop) : Prop where
  area : Area g B N (fun _ => True)
  property : ∀ i x, B i → g.bodies.val[i.val]? = some x → ∀ m ∈ x.properties.val,
    ∀ p, g.members.val[m.val]? = some p → ¬Child g p.body
  block : ∀ n e, N n → g.nodes.val[n.val]? = some e → ∀ i, e.term = .Block i → ¬Child g i

variable {g h : graph.Graph} {root : graph.Instance} {B : graph.Instance → Prop}
  {N side : graph.Node → Prop} {up : graph.Node → Option Job}
  {write : graph.Instance → Option graph.Member}

private theorem nodes (sole : Sole h B N side up write) :
    ∀ n, (N n ∧ Needed h root (.row n)) ∨ side n →
      ∃ e xs, h.nodes.val[n.val]? = some e ∧ children h e.term = some xs ∧
        (∀ x ∈ xs, (N x.1 ∧ Needed h root (.row x.1)) ∨ side x.1) ∧
        ∀ i, e.term = .Block i → B i ∧ Needed h root (.body i) := by
  intro n live
  rcases live with ⟨hit,live⟩|aside
  · obtain ⟨e,xs,read,order,_,each,blocks⟩ := sole.node n hit
    have head : (expression n xs e.term).head = .row n := by cases e.term <;> rfl
    have ask : ∀ j ∈ (expression n xs e.term).below, Needed h root j :=
      fun _ mem => .next (.row read order) (by rwa [head]) mem
    refine ⟨e,xs,read,order,fun x mem => ?_,fun i eq => ⟨blocks i eq,ask _ ?_⟩⟩
    · by_cases fallback : x.2 = .inr .Fallback
      · exact .inr ((each x mem).1 fallback)
      refine .inl ⟨((each x mem).2 fallback).1,ask _ ?_⟩
      have below : (expression n xs e.term).below = xs.flatMap target := by
        cases eq : e.term
        case Block =>
          rw [eq] at order
          cases Option.some.inj order
          cases mem
        all_goals rfl
      rw [below]
      refine List.mem_flatMap.mpr ⟨x,mem,?_⟩
      obtain ⟨c,p⟩ := x
      unfold SourceImage.Discovery.target
      split
      · next eq => cases eq; exact (fallback rfl).elim
      next eq => cases eq; exact List.mem_singleton_self _
    rw [eq]
    exact List.mem_singleton_self _
  obtain ⟨e,read,shape⟩ := sole.side n aside
  rcases shape with ⟨k,eq⟩ | ⟨o,l,r,eq,deeper⟩
  · exact ⟨e,[],read,by rw [eq]; rfl,by simp,fun _ h => by cases eq.symm.trans h⟩
  refine ⟨e,[(o,.inr .Grace)],read,by rw [eq]; rfl,?_,fun _ h => by cases eq.symm.trans h⟩
  intro x mem
  cases List.mem_singleton.mp mem
  exact .inr deeper

open Lowering in
theorem zone {unit t cap profile d}
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (old : OutsideArms g) (empty : containsRows g 0#usize [])
    (index : Words.Indexed g.names) (count : Counted g) (fit : Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (start : lower.root (baseOf unit g) d = .ok (some root))
    (retain : Lowering.Keeps g.bodies.val h.bodies.val)
    (part : Region g h root) (inside : root.val < h.bodies.val.length) :
    ∃ B N, Zone h B N ∧ B root ∧ ¬Child h root := by
  have shape := SourceScheduledResolution.shape_of_names SourceScheduledResolution.open_names
    _ _ _ _ read _ _ _ index count fit empty call
  obtain ⟨bodies,here,aside,_,_,sole,base,_,_⟩ := region_sole part inside shape
    (family_members index fit call)
  have taken : ∀ i, Needed h root (.body i) → Child h i →
      Asked h root i ∧ i.val ∉ Absent.Bill.destinations h := by
    rintro i active ⟨x,mem,family,b,hit,rfl⟩
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨j,rfl⟩ := Lowering.address
      ((List.getElem?_eq_some_iff.mp get).choose.trans_le h.bodies.property)
    by_cases earlier : j.val < g.bodies.val.length
    · have place := List.getElem?_eq_getElem earlier
      cases Option.some.inj ((retain _ _ place).symm.trans get)
      have high : g.bodies.val.length ≤ b.body.val := part.fresh _ active
      exact (Nat.not_lt_of_le high (old.arms _ (List.getElem_mem earlier) b hit)).elim
    exact (clause_target read clean old empty index count fit call start
      (Nat.le_of_not_gt earlier) get family b hit).2
  let body := fun i => bodies i ∧ Needed h root (.body i)
  let row := fun n => (here n ∧ Needed h root (.row n)) ∨ aside n
  have field : ∀ i x, body i → h.bodies.val[i.val]? = some x → ∀ m ∈ x.properties.val,
      ∃ p, h.members.val[m.val]? = some p ∧ body p.body := by
    rintro i x ⟨ok,live⟩ get m mem
    obtain ⟨_,place,stead⟩ := sole.body i ok
    cases Option.some.inj (place.symm.trans get)
    obtain ⟨p,hit,good,_⟩ := stead.members m mem
    refine ⟨p,hit,good,.next (.body get) live ?_⟩
    change Job.body p.body ∈ contents h x
    have ne : x.kind ≠ .Family := fun eq => by rw [stead.family eq] at mem; cases mem
    rw [(prior% SourceWrittenPaths SourceAdmission.SourceBranches.Pursued.ordinary) h ne]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨m,mem,by simp only [propJob,hit]⟩))
  refine ⟨body,row,⟨⟨?_,nodes sole⟩,?_,?_⟩,⟨base,.start⟩,?_⟩
  · rintro i ⟨ok,live⟩
    obtain ⟨x,get,stead⟩ := sole.body i ok
    obtain ⟨v,left,opens⟩ := stead.opens
    obtain ⟨w,right,_,outputs⟩ := stead.output
    have ask : ∀ j ∈ contents h x, Needed h root j := fun _ hit => .next (.body get) live hit
    refine ⟨x,get,⟨v,left,?_,fun n mem => .inl ⟨opens n mem,ask _ ?_⟩⟩,
      ⟨w,right,fun n mem => ⟨.inl ⟨(outputs n mem).1,ask _ ?_⟩,trivial⟩⟩,
      fun kind b hit => ⟨stead.arms kind b hit,ask _ ?_⟩,field _ _ ⟨ok,live⟩ get⟩
    · intro kind
      obtain ⟨_,hit,nil⟩ := (shape.family i x (part.fresh _ live) get kind).1
      cases Option.some.inj (hit.symm.trans left)
      exact nil
    · exact List.mem_append_left _ (by simp [rowJobs,left,mem])
    · by_cases kind : x.kind = .Family
      · obtain ⟨_,hit,nil⟩ := (shape.family i x (part.fresh _ live) get kind).2
        cases Option.some.inj (hit.symm.trans right)
        rw [nil] at mem
        cases mem
      rw [(prior% SourceWrittenPaths SourceAdmission.SourceBranches.Pursued.ordinary) h kind]
      exact List.mem_append_right _ (List.mem_append_right _ (by simp [rowJobs,right,mem]))
    rw [contents,kind]
    exact List.mem_append_right _ (List.mem_map_of_mem hit)
  · intro i x ok get m mem p at_ child
    obtain ⟨_,hit,_,live⟩ := field i x ok get m mem
    cases Option.some.inj (hit.symm.trans at_)
    exact (taken _ live child).2 (List.mem_map_of_mem (List.mem_of_getElem? at_))
  · intro n e ok get i block child
    rcases ok with ⟨one,live⟩|other
    · obtain ⟨_,_,again,_,_,enter⟩ := nodes (root := root) sole n (.inl ⟨one,live⟩)
      cases Option.some.inj (get.symm.trans again)
      exact ((taken i (enter i block).2 child).1.apart part.single).2 n e live get block
    obtain ⟨_,hit,alt⟩ := sole.side n other
    cases Option.some.inj (hit.symm.trans get)
    rcases alt with ⟨_,eq⟩ | ⟨_,_,_,eq,_⟩ <;> cases block.symm.trans eq
  intro child
  exact ((taken root .start child).1.apart part.single).1 rfl

end RustM4.Configured.SourceClauseArrival
