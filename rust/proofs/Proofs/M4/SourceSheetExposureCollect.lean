import Proofs.M4.SourceSheetExposureExpressions

/-! Collection on the completed scope order. Neither body opens any
providers. The declaration is a written body, never a holder. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open exposure.collect

variable {a : Analysis} {f z : exposure.Flow} {i : graph.Instance}
  {x : graph.Algorithm} {n : graph.Node} {m : graph.Member} {d j r : Nat}

private theorem empty_opens (body : graph.Graph.body a.program i = .ok x)
    (opens : Bundle a.program x.opens []) :
    exposure.paths.Flow.opens f a.program a.scopes a.facts a.map i = .ok f := by
  obtain ⟨xs,get,nil⟩ := bundle opens
  have empty : Rest ⟨xs,0⟩ [] := by simp [Rest,nil]
  rw [exposure.paths.Flow.opens,body,bind_ok,get,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
    exposure.paths.Flow.opens_loop0,exhausted empty,bind_ok]
  rfl

private theorem root_body (h : Quiet a f) (base : MainRow a x n) (piece : Piece a n d j)
    (run : Flow.body f a.program a.scopes a.facts a.map 0#usize (some 0#usize) = .ok z) :
    Quiet a z ∧ Pays f.clock z.clock d 0 := by
  obtain ⟨l,level,gate⟩ := base.ingress
  obtain ⟨xs,get,eq⟩ := bundle base.output
  have rest : Rest ⟨xs,0⟩ [n] := by simp [Rest,eq]
  obtain ⟨it,one,done⟩ := more rest
  simp only [Flow.body,base.body,bind_ok,level,gate,empty_opens (a := a) base.body base.opens,
    base.kind,get,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at run
  rw [Flow.body_loop15,one,bind_ok] at run
  simp only [uncurry_apply_pair,↓reduceIte,bind_ok] at run
  obtain ⟨⟨p,k⟩,install,run⟩ := returned run
  obtain ⟨⟨slot,g⟩,make,install⟩ := returned install
  obtain ⟨v,_,install⟩ := returned install
  obtain ⟨b,link,install⟩ := returned install
  cases Result.ok_injective install
  obtain ⟨u,walk,run⟩ := returned run
  rw [Flow.body_loop15,exhausted done,bind_ok] at run
  cases Result.ok_injective run
  obtain ⟨ok,same⟩ := h.slot make
  have mid : Quiet a {g with row_slots := v} := ⟨ok.levels,ok.work,ok.body⟩
  obtain ⟨now,tick⟩ := mid.edge link
  obtain ⟨last,paid⟩ := expression now piece walk
  rw [tick] at paid
  exact ⟨last,by rw [← same]; exact paid⟩

private theorem member_body (h : Quiet a f) (decl : Declaration a m i r)
    (run : Flow.body f a.program a.scopes a.facts a.map i (some 0#usize) = .ok z) :
    Quiet a z ∧ Pays f.clock z.clock 1 r := by
  obtain ⟨l,level,gate⟩ := decl.ingress
  obtain ⟨y,n,body,kind,_,_,opens,out,item⟩ := decl.body
  simp only [Flow.body,body,bind_ok,level,gate] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨g,read,run⟩ := returned run
    rw [kind] at run
    cases Result.ok_injective run
    obtain ⟨ok,eq⟩ := h.read read
    exact ⟨ok,by rw [eq]; exact (Pays.zero _).more (by omega) (by omega)⟩
  obtain ⟨xs,get,eq⟩ := bundle out
  have rest : Rest ⟨xs,0⟩ [n] := by simp [Rest,eq]
  obtain ⟨it,one,done⟩ := more rest
  simp only [empty_opens (a := a) body opens,bind_ok,kind,get,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at run
  rw [Flow.body_loop21,one,bind_ok] at run
  simp only [uncurry_apply_pair,decl.apart.symm,↓reduceIte,bind_ok,Bool.false_eq_true] at run
  obtain ⟨u,walk,run⟩ := returned run
  rw [Flow.body_loop21,exhausted done,bind_ok] at run
  cases Result.ok_injective run
  exact local_expression h decl item walk


private def properties (a : Analysis) (i : graph.Instance) (it : Iter graph.Member)
    (f : exposure.Flow) :=
  Flow.collect_loop0_loop0 it f a.program a.scopes.levels a.scopes.order
    a.scopes.earlier a.scopes.start a.scopes.regions a.scopes.unused a.scopes.sites
    a.scopes.properties a.scopes.captures a.scopes.inferred a.scopes.excluded
    a.scopes.indexed a.scopes.module_reads a.facts a.map i

private def bodies (a : Analysis) (it : Iter graph.Instance) (f : exposure.Flow) :=
  Flow.collect_loop0 it f a.program a.scopes.levels a.scopes.order
    a.scopes.earlier a.scopes.start a.scopes.regions a.scopes.unused a.scopes.sites
    a.scopes.properties a.scopes.captures a.scopes.inferred a.scopes.excluded
    a.scopes.indexed a.scopes.module_reads a.facts a.map (some 0#usize)

private def Plain (a : Analysis) (ms : List graph.Member) : Prop :=
  ∀ m ∈ ms, ∃ p x, graph.Graph.property a.program m = .ok p ∧
    graph.Graph.body a.program p.body = .ok x ∧ x.assignment = none

private theorem skip {ms} {it : Iter graph.Member} (h : Plain a ms) (rest : Rest it ms) :
    properties a i it f = .ok f := by
  induction ms generalizing it with
  | nil =>
    rw [properties,Flow.collect_loop0_loop0,exhausted rest,bind_ok]
    rfl
  | cons m ms ih =>
    obtain ⟨p,x,get,body,free⟩ := h m (by simp)
    obtain ⟨u,one,later⟩ := more rest
    rw [properties,Flow.collect_loop0_loop0,one,bind_ok]
    simp only [uncurry_apply_pair,get,body,free,bind_ok,Bool.false_eq_true,↓reduceIte]
    exact ih (fun n mem => h n (List.mem_cons_of_mem _ mem)) later

private inductive Order (a : Analysis) : List graph.Instance → Nat → Nat → Prop where
  | nil : Order a [] 0 0
  | cons {i ids x w d r b} : graph.Graph.body a.program i = .ok x → Plain a x.properties.val →
      (∀ f z, Quiet a f →
        Flow.body f a.program a.scopes a.facts a.map i (some 0#usize) = .ok z →
        Quiet a z ∧ Pays f.clock z.clock w r) →
      Order a ids d b → Order a (i::ids) (1+w+d) (r+b)

private theorem ordered {ids} {it : Iter graph.Instance} (order : Order a ids d r)
    (h : Quiet a f) (rest : Rest it ids) (run : bodies a it f = .ok z) :
    Quiet a z ∧ Pays f.clock z.clock d r := by
  induction order generalizing it f with
  | nil =>
    rw [bodies,Flow.collect_loop0,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨h,Pays.zero _⟩
  | @cons i ids x w d r b get plain walk _ ih =>
    obtain ⟨u,one,later⟩ := more rest
    rw [bodies,Flow.collect_loop0,one,bind_ok] at run
    obtain ⟨⟨ok,t⟩,tick,run⟩ := returned run
    cases ok with
    | false =>
      cases Result.ok_injective run
      exact ⟨h.clock t,(debit tick).more (by omega) (by omega)⟩
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte,get,bind_ok,core.slice.Slice.iter] at run
      obtain ⟨g,call,run⟩ := returned run
      obtain ⟨mid,paid⟩ := walk _ _ (h.clock t) call
      have start : Rest ⟨alloc.vec.Vec.deref x.properties,0⟩ x.properties.val := by simp [Rest]
      have eq := skip (i := i) (f := g) plain start
      unfold properties at eq
      rw [eq,bind_ok] at run
      obtain ⟨last,cost⟩ := ih mid later run
      exact ⟨last,(((debit tick).trans paid).trans cost).more le_rfl (by omega)⟩

theorem collect (h : Quiet a f) (board : Board a d j r)
    (run : Flow.collect f a.program a.scopes a.facts a.map (some 0#usize) = .ok z) :
    Quiet a z ∧ Pays f.clock z.clock d r := by
  rw [Flow.collect,core.slice.Slice.iter,bind_ok] at run
  have start : Rest ⟨alloc.vec.Vec.deref a.scopes.order,0⟩ a.scopes.order.val := by simp [Rest]
  cases board with
  | literal base props order piece =>
    rw [order] at start
    exact ordered (.cons base.body (by simp [Plain,props])
      (fun _ _ ok => root_body ok base piece) .nil) h start run
  | @application x n m i d j r base props order piece decl =>
    rw [order] at start
    obtain ⟨p,at_,key⟩ := decl.member
    obtain ⟨y,_,get,_,free,none_,_⟩ := decl.body
    have plain : Plain a x.properties.val := by
      rw [props]
      intro k mem
      cases List.mem_singleton.mp mem
      exact ⟨p,y,at_,by rw [key]; exact get,free⟩
    obtain ⟨ok,paid⟩ := ordered (.cons base.body plain (fun _ _ ok => root_body ok base piece)
      (.cons get (by simp [Plain,none_]) (fun _ _ ok => member_body ok decl) .nil)) h start run
    exact ⟨ok,paid.more (by omega) (by omega)⟩

end RustM4.Sheet.SourceSheetExposure
