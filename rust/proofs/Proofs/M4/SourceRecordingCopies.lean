import Proofs.M4.SourceRecordingGood

/-! A copied row list, comparison or expression reads the new forms of its
parts. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2

variable {S : graph.Node → Prop} {N : Nat} {O : Nat → Prop} {g h : graph.Graph}
  {m u : overlay.Map} {n z : graph.Node} {r q : graph.Rows}

theorem items_read {s : Slice graph.Node} (call : graph.Graph.bundle_items g r = .ok s) :
    ∃ v, g.rows.val[r.val]? = some v ∧ s.val = v.val := by
  unfold graph.Graph.bundle_items at call
  simp only [fetch,deref_val,bind_ok] at call
  split at call
  · simp at call
  · rename_i v read
    cases Result.ok_injective call
    exact ⟨v,read,deref_val v⟩

private theorem bundle_loop (P : Sited S N O g m) (xs : List graph.Node) :
    ∀ it c list d out, Rest it xs → (∀ x ∈ xs, Good S N O g x) → (∀ x ∈ list.val, Good S N O g x) →
      overlay.Map.bundle_loop it m c list = .ok (d,out) → ∀ x ∈ out.val, Good S N O g x := by
  induction xs with
  | nil =>
    intro it c list d out rest _ done call
    rw [overlay.Map.bundle_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact done
  | cons y ys ih =>
    intro it c list d out rest todo done call
    obtain ⟨next,step,rest⟩ := more rest
    rw [overlay.Map.bundle_loop,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨z,out_,call⟩ := returned call
    obtain ⟨c1,_,call⟩ := returned call
    obtain ⟨list1,push,call⟩ := returned call
    refine ih next c1 list1 d out rest (fun x hit => todo x (.tail _ hit)) (fun x hit => ?_) call
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact done x hit
    · exact P.output out_ (todo y (.head _))

/-- A row list of the new forms. -/
theorem copied_row (P : Sited S N O g m) (call : overlay.Map.bundle m g r = .ok (q,h)) :
    Step S N O g h m ∧ (Row S N O g r → Row S N O h q) := by
  unfold overlay.Map.bundle at call
  obtain ⟨s,read,call⟩ := returned call
  obtain ⟨v,at_,items⟩ := items_read read
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok] at call
  obtain ⟨⟨c,list⟩,walk,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨step,_,_,good⟩ := made_row P call
    refine ⟨step,fun row => good ?_⟩
    obtain ⟨_,w,read,fine⟩ := row
    cases Option.some.inj (at_.symm.trans read)
    exact bundle_loop P _ _ _ _ _ _ (rest_start s) (items ▸ fine) (by simp) walk
  · cases Result.ok_injective call
    exact ⟨.refl P,id⟩

private theorem comparison_loop (P : Sited S N O g m) (xs : List graph.Link) :
    ∀ it c list d out, Rest it xs → (∀ x ∈ xs, Good S N O g x.operand) →
      (∀ x ∈ list.val, Good S N O g x.operand) →
      overlay.Map.comparison_loop it m c list = .ok (d,out) →
        ∀ x ∈ out.val, Good S N O g x.operand := by
  induction xs with
  | nil =>
    intro it c list d out rest _ done call
    rw [overlay.Map.comparison_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact done
  | cons y ys ih =>
    intro it c list d out rest todo done call
    obtain ⟨next,step,rest⟩ := more rest
    rw [overlay.Map.comparison_loop,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨z,out_,call⟩ := returned call
    obtain ⟨c1,_,call⟩ := returned call
    obtain ⟨list1,push,call⟩ := returned call
    refine ih next c1 list1 d out rest (fun x hit => todo x (.tail _ hit)) (fun x hit => ?_) call
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact done x hit
    · exact P.output out_ (todo y (.head _))

private theorem copied_chain {c d : graph.Chain} (P : Sited S N O g m)
    (call : overlay.Map.comparison m g c = .ok (d,h)) :
    Step S N O g h m ∧ ((∃ v, g.links.val[c.val]? = some v ∧ ∀ x ∈ v.val, Good S N O g x.operand) →
      ∃ v, h.links.val[d.val]? = some v ∧ ∀ x ∈ v.val, Good S N O h x.operand) := by
  unfold overlay.Map.comparison at call
  simp only [fetch,deref_val,bind_ok] at call
  cases read : g.links.val[c.val]? with
  | none =>
    simp only [read] at call
    cases Result.ok_injective call
    exact ⟨.refl P,fun ⟨_,bad,_⟩ => by cases bad⟩
  | some v =>
    simp only [read] at call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨⟨c1,list⟩,walk,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨ls,push,call⟩ := returned call
      cases Result.ok_injective call
      have links := Host.pushedAny push
      have G : Longer g {g with links := ls} :=
        ⟨List.prefix_rfl,⟨[list],links.symm⟩,fun _ _ _ read => read,le_rfl⟩
      refine ⟨⟨G,rfl,P.grow G.any⟩,fun ⟨w,same,good⟩ => ?_⟩
      cases Option.some.inj same
      refine ⟨list,?_,fun x hit => (comparison_loop P _ _ _ _ _ _ (rest_start v.deref)
        (by simpa only [deref_val] using good) (by simp) walk x hit).grow G.any⟩
      change ls.val[_]? = _
      rw [links]
      simp
    · cases Result.ok_injective call
      exact ⟨.refl P,fun ⟨w,same,good⟩ => ⟨w,read.trans same,good⟩⟩

private theorem lift_row {F : alloc.vec.Vec graph.Node → List Ownership.Address}
    {v : alloc.vec.Vec graph.Node} (read : g.rows.val[r.val]? = some v) :
    g.rows.val[r.val]?.map F = some (F v) := by rw [read]; rfl

theorem fine_row (R : Row S N O g r) :
    Fine S N O g (.Capture r) ∧ Fine S N O g (.List r) := by
  obtain ⟨shut,v,read,good⟩ := R
  refine ⟨⟨fun q own => ?_,_,lift_row read,?_⟩,
    ⟨fun q own => ?_,_,lift_row read,?_⟩⟩
  · cases own
    exact shut
  · simpa [Ownership.tagged] using good
  · cases own
    exact shut
  · simpa [Ownership.tagged] using good

theorem arguments_mem {xs : List graph.Node} {x : Ownership.Address}
    (hit : x ∈ Ownership.arguments xs) : x.1 ∈ xs := by
  simp only [Ownership.arguments,List.mem_map] at hit
  obtain ⟨y,mem,rfl⟩ := hit
  exact List.fst_mem_of_mem_zipIdx mem

theorem fine_call (good : Good S N O g n) (R : Row S N O g r) : Fine S N O g (.Call n r) := by
  obtain ⟨shut,v,read,fine⟩ := R
  refine ⟨fun q own => ?_,_,lift_row read,fun x hit => ?_⟩
  · cases own
    exact shut
  · rcases List.mem_cons.mp hit with rfl | hit
    · exact good
    · exact fine _ (arguments_mem hit)

private theorem fine_select (good : Good S N O g n) (R : Row S N O g r) :
    Fine S N O g (.Select n r) := by
  obtain ⟨shut,v,read,fine⟩ := R
  refine ⟨fun q own => ?_,_,lift_row read,fun x hit => ?_⟩
  · cases own
    exact shut
  · rcases List.mem_cons.mp hit with rfl | hit
    · exact good
    · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
      exact fine _ mem

theorem fine_dot {a b} {o : Option graph.Rows} (good : Good S N O g n) (other : Good S N O g z)
    (R : ∀ r, o = some r → Row S N O g r) : Fine S N O g (.Dot n a b o z) := by
  cases o with
  | none =>
    refine ⟨fun q own => (by cases own),_,rfl,fun x hit => ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact good
    · exact other
  | some r =>
    obtain ⟨shut,v,read,fine⟩ := R r rfl
    refine ⟨fun q own => ?_,_,lift_row read,
      fun x hit => ?_⟩
    · cases own
      exact shut
    · rcases List.mem_cons.mp hit with rfl | hit
      · exact good
      rcases List.mem_cons.mp hit with rfl | hit
      · exact other
      · exact fine _ (arguments_mem hit)

/-- What `Fine` says about the parts of a term. -/
theorem Fine.row (fine : Fine S N O g (.Capture r) ∨ Fine S N O g (.List r) ∨
    (∃ n, Fine S N O g (.Call n r)) ∨ (∃ n, Fine S N O g (.Select n r)) ∨
      ∃ n a b z, Fine S N O g (.Dot n a b (some r) z)) : Row S N O g r := by
  rcases fine with ⟨shut,es,parts,good⟩ | ⟨shut,es,parts,good⟩ | ⟨_,shut,es,parts,good⟩ |
    ⟨_,shut,es,parts,good⟩ | ⟨_,_,_,_,shut,es,parts,good⟩
  all_goals
    simp only [Ownership.children,Option.map_eq_some_iff] at parts
    obtain ⟨v,read,rfl⟩ := parts
    refine ⟨shut r rfl,v,read,fun x hit => ?_⟩
  · exact good _ (List.mem_map.mpr ⟨x,hit,rfl⟩)
  · exact good _ (List.mem_map.mpr ⟨x,hit,rfl⟩)
  · obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp hit
    exact good (x,.inl i) (.tail _ (List.mem_map.mpr ⟨(x,i),by simpa [List.mem_zipIdx_iff_getElem?]
      using at_,rfl⟩))
  · exact good _ (.tail _ (List.mem_map.mpr ⟨x,hit,rfl⟩))
  · obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp hit
    exact good (x,.inl i) (.tail _ (.tail _ (List.mem_map.mpr ⟨(x,i),by
      simpa [List.mem_zipIdx_iff_getElem?] using at_,rfl⟩)))

theorem fine_leaf {t : graph.Term} (parts : Ownership.children g t = some [])
    (own : lent t = none) : Fine S N O g t :=
  ⟨fun r eq => (by rw [own] at eq; cases eq),_,parts,nofun⟩

theorem fine_one {t : graph.Term} {x : Ownership.Address}
    (parts : Ownership.children g t = some [x]) (own : lent t = none) (good : Good S N O g x.1) :
    Fine S N O g t :=
  ⟨fun r eq => (by rw [own] at eq; cases eq),_,parts,fun y hit => by
    cases List.mem_singleton.mp hit
    exact good⟩

theorem expr_read {e : graph.Expression} (call : graph.Graph.expr g n = .ok e) :
    g.nodes.val[n.val]? = some e := (Admit.expr_iff ..).mp call

/-- A copy of a good expression over the new forms of its parts is good. -/
theorem copied (P : Sited S N O g m) (call : overlay.Map.children m g n = .ok (z,u,h)) :
    Step S N O g h u ∧ (Good S N O g n → Good S N O h z) := by
  unfold overlay.Map.children at call
  obtain ⟨e,read,call⟩ := returned call
  have parts (good : Good S N O g n) : Fine S N O g e.term := by
    obtain ⟨x,at_,fine⟩ := P.parts good
    cases Option.some.inj (at_.symm.trans (expr_read read))
    exact fine
  cases term : e.term
  case Number | Text | Boolean | Empty | Read | Parameter | Hole | Block =>
    simp only [term] at call
    cases Result.ok_injective call
    exact ⟨.refl P,id⟩
  case Grace x a b =>
    simp only [term] at call
    obtain ⟨y,out,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨.refl P,fun good => P.output out ?_⟩
    have fine := parts good
    rw [term] at fine
    exact fine.2.choose_spec.2 _ (by rw [← Option.some.inj fine.2.choose_spec.1]; simp; rfl)
  case Capture r =>
    simp only [term] at call
    obtain ⟨⟨r1,g1⟩,bundle,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨one,row⟩ := copied_row P bundle
    have two := made_from one.placed call
    exact ⟨one.trans two.toStep,fun good => two.good nofun (fine_row (row
      (Fine.row (.inl (term ▸ parts good))))).1⟩
  case List r =>
    simp only [term] at call
    obtain ⟨⟨r1,g1⟩,bundle,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨one,row⟩ := copied_row P bundle
    have two := made_from one.placed call
    exact ⟨one.trans two.toStep,fun good => two.good nofun (fine_row (row
      (Fine.row (.inr (.inl (term ▸ parts good)))))).2⟩
  case Call x r =>
    simp only [term] at call
    obtain ⟨y,out,call⟩ := returned call
    obtain ⟨⟨r1,g1⟩,bundle,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨one,row⟩ := copied_row P bundle
    have two := made_from one.placed call
    refine ⟨one.trans two.toStep,fun good => two.good nofun ?_⟩
    have fine := term ▸ parts good
    refine fine_call ((P.output out ?_).grow one.grows) (row (Fine.row (.inr (.inr (.inl ⟨x,fine⟩)))))
    obtain ⟨_,es,at_,below⟩ := fine
    simp only [Ownership.children,Option.map_eq_some_iff] at at_
    obtain ⟨_,_,rfl⟩ := at_
    exact below _ (.head _)
  case Dot x a b o w =>
    simp only [term] at call
    obtain ⟨⟨g1,o1⟩,slots,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨y,out,call⟩ := returned call
    obtain ⟨y1,out1,call⟩ := returned call
    have bundle : Step S N O g g1 m ∧ ((∀ r, o = some r → Row S N O g r) →
        ∀ r, o1 = some r → Row S N O g1 r) := by
      cases o with
      | none =>
        cases Result.ok_injective slots
        exact ⟨.refl P,fun _ => nofun⟩
      | some r =>
        obtain ⟨⟨r1,g2⟩,bundle,slots⟩ := returned slots
        cases Result.ok_injective slots
        obtain ⟨one,row⟩ := copied_row P bundle
        refine ⟨one,fun old q eq => ?_⟩
        cases eq
        exact row (old r rfl)
    obtain ⟨one,row⟩ := bundle
    have two := made_from one.placed call
    refine ⟨one.trans two.toStep,fun good => two.good nofun ?_⟩
    have fine := term ▸ parts good
    have both : Good S N O g x ∧ Good S N O g w := by
      obtain ⟨_,es,at_,below⟩ := fine
      cases o with
      | none =>
        cases at_
        exact ⟨below _ (.head _),below _ (.tail _ (.head _))⟩
      | some r =>
        simp only [Ownership.children,Option.map_eq_some_iff] at at_
        obtain ⟨_,_,rfl⟩ := at_
        exact ⟨below _ (.head _),below _ (.tail _ (.head _))⟩
    refine fine_dot ((P.output out both.1).grow one.grows) ((P.output out1 both.2).grow one.grows)
      (row fun r eq => ?_)
    subst eq
    exact Fine.row (.inr (.inr (.inr (.inr ⟨_,_,_,_,fine⟩))))
  case Select x r =>
    simp only [term] at call
    obtain ⟨y,out,call⟩ := returned call
    obtain ⟨⟨r1,g1⟩,bundle,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨one,row⟩ := copied_row P bundle
    have two := made_from one.placed call
    refine ⟨one.trans two.toStep,fun good => two.good nofun ?_⟩
    have fine := term ▸ parts good
    refine fine_select ((P.output out ?_).grow one.grows)
      (row (Fine.row (.inr (.inr (.inr (.inl ⟨x,fine⟩))))))
    obtain ⟨_,es,at_,below⟩ := fine
    simp only [Ownership.children,Option.map_eq_some_iff] at at_
    obtain ⟨_,_,rfl⟩ := at_
    exact below _ (.head _)
  case Spread x s =>
    simp only [term] at call
    obtain ⟨y,out,call⟩ := returned call
    have two := made_from P call
    refine ⟨two.toStep,fun good => two.good nofun (fine_one rfl rfl (P.output out ?_))⟩
    obtain ⟨_,es,at_,below⟩ := term ▸ parts good
    cases at_
    exact below _ (.head _)
  case Unary a x =>
    simp only [term] at call
    obtain ⟨y,out,call⟩ := returned call
    have two := made_from P call
    refine ⟨two.toStep,fun good => two.good nofun (fine_one rfl rfl (P.output out ?_))⟩
    obtain ⟨_,es,at_,below⟩ := term ▸ parts good
    cases at_
    exact below _ (.head _)
  case Binary a x w =>
    simp only [term] at call
    obtain ⟨y,out,call⟩ := returned call
    obtain ⟨y1,out1,call⟩ := returned call
    have two := made_from P call
    refine ⟨two.toStep,fun good => two.good nofun ⟨nofun,_,rfl,fun q hit => ?_⟩⟩
    obtain ⟨_,es,at_,below⟩ := term ▸ parts good
    cases at_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact P.output out (below _ (.head _))
    · exact P.output out1 (below _ (.tail _ (.head _)))
  case Comparison x c =>
    simp only [term] at call
    obtain ⟨y,out,call⟩ := returned call
    obtain ⟨⟨c1,g1⟩,bundle,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨one,chain⟩ := copied_chain P bundle
    have two := made_from one.placed call
    refine ⟨one.trans two.toStep,fun good => two.good nofun ?_⟩
    obtain ⟨_,es,at_,below⟩ := term ▸ parts good
    simp only [Ownership.children,Option.map_eq_some_iff] at at_
    obtain ⟨v,links,rfl⟩ := at_
    obtain ⟨w,new,fine⟩ := chain ⟨v,links,fun l hit => below (Ownership.tagged .Operand l.operand)
      (.tail _ (List.mem_map.mpr ⟨l,hit,rfl⟩))⟩
    refine ⟨nofun,_,by simp only [Ownership.children,new,Option.map_some]; rfl,fun q hit => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · exact (P.output out (below _ (.head _))).grow one.grows
    · obtain ⟨l,mem,rfl⟩ := List.mem_map.mp hit
      exact fine l mem

end RustM4.Configured.SourceRecording
