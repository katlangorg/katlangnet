import Proofs.Demand

/-! One positional decision for the extracted consumer, source trace and production need environment. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution.Invocation

variable (w : Invocation)

theorem param_bound (i : Aeneas.Std.Usize) (h : w.head.body = .Parameter i) :
    i.val < w.ps.length := by
  have b := w.ready.body
  rw [h] at b
  cases hb : w.app.body.term <;> simp only [hb,Elab.Body] at b
  · rw [b.2]
    have lt := List.idxOf_lt_length_iff.mpr b.1
    simpa [names,ps,patterns] using lt

def AtName {α : Type} (xs : List α) (n : Span) (src : NeedSource α) : Prop :=
  ident w.text n ∈ w.ns ∧
    (needLevelSources w.ps xs)[w.ns.idxOf (ident w.text n)]? = some src

variable {α β : Type} {xs : List α} {n : Span} {src : NeedSource α} {w}

theorem AtName.map (h : w.AtName xs n src) (f : α → β) :
    w.AtName (xs.map f) n (src.map f) := by
  refine ⟨h.1,?_⟩
  rw [need_level_sources_are_parametric,List.getElem?_map,h.2]
  rfl

theorem AtName.original (h : w.AtName xs n src)
    (gate : needAcceptsCardinality w.ps xs.length = true) :
    src.items.Sublist xs := by
  have mem := List.mem_of_getElem? h.2
  have sub := (List.singleton_sublist.mpr mem).flatMap NeedSource.items
  rw [(need_level_sources_conserve_the_supply w.ps xs w.valid gate).1] at sub
  simpa using sub

/-- The selected positions are expressed in the *unmapped* supply. The
extracted computation sees their Rust projection. The production evaluator
and demand trace can project exactly those same positions independently. -/
inductive Choice (w : Invocation) (xs : List α) (f : α → evaluation.Cell) :
    evaluation.Selection → Prop where
  | constant (l : syntax.Literal) (body : w.app.body.term = .Literal l) :
      Choice w xs f (.Constant (literalItem l))
  | one (n : Span) (x : α) (body : w.app.body.term = .Reference n)
      (source : w.AtName xs n (.cell x)) : Choice w xs f (.One (f x))
  | many (n : Span) (ys : List α) (slice : Aeneas.Std.Slice evaluation.Cell)
      (body : w.app.body.term = .Reference n)
      (source : w.AtName xs n (.collector ys)) (exactSlice : slice.val = ys.map f) :
      Choice w xs f (.Many slice)

variable {f : α → evaluation.Cell} {slice : Aeneas.Std.Slice evaluation.Cell}
    {site : Span} {level : evaluation.CallLevel}

theorem select (supply : slice.val = xs.map f)
    (accepted : needAcceptsCardinality w.ps xs.length = true) (site : Span) (level : evaluation.CallLevel) :
    ∃ choice, evaluation.enter w.head slice site level = .ok (.Ok choice) ∧ Choice w xs f choice := by
  have spec := (supply_binding w.head w.ps slice site level w.ready.kinds w.valid w.param_bound).2
  rw [supply,List.length_map,ite_eq_left accepted] at spec
  obtain ⟨choice,run,read⟩ := spec
  refine ⟨choice,run,?_⟩
  have b := w.ready.body
  cases hb : w.head.body with
  | Constant l =>
    rw [hb] at read b
    obtain ⟨c,lit,rfl⟩ := read
    rw [literal_value] at lit
    simp at lit
    subst c
    apply Choice.constant
    cases ht : w.app.body.term <;> simp [ht,Elab.Body] at b
    rw [b]
  | Parameter i =>
    rw [hb] at read b
    obtain ⟨source,atIndex,agree⟩ := read
    rw [need_level_sources_are_parametric,List.getElem?_map] at atIndex
    obtain ⟨original,get,rfl⟩ := Option.map_eq_some_iff.mp atIndex
    cases ht : w.app.body.term <;> simp only [ht,Elab.Body] at b
    · rename_i n
      rw [b.2] at get
      have atName : w.AtName xs n original := ⟨b.1,get⟩
      cases original <;> cases choice <;> simp only [selected,NeedSource.map] at agree
      · subst_vars
        exact Choice.one _ _ ht atName
      · exact Choice.many _ _ _ ht atName agree

theorem reject (supply : slice.val = xs.map f)
    (bad : needAcceptsCardinality w.ps xs.length = false) (site : Span) (level : evaluation.CallLevel) :
    ∃ a : evaluation.Arity, evaluation.enter w.head slice site level = .ok (.Err (.Arity a)) ∧
        a.minimum.val = w.minimum ∧ a.actual.val = xs.length ∧ a.site = site ∧ a.level = level := by
  have spec := (supply_binding w.head w.ps slice site level w.ready.kinds w.valid w.param_bound).2
  rw [supply,List.length_map,bad,ite_eq_right (by decide)] at spec
  exact spec

/-- A parameter on an accepted empty supply must denote the empty
collector. This is derived from source conservation, including fixed
suffixes, without assuming which signatures can accept zero. -/
def zeroItem (w : Invocation) : evaluation.Item :=
  match w.app.body.term with
  | .Literal l => literalItem l
  | _ => .EmptyList

def EmptySelection (w : Invocation) : evaluation.Selection → Prop
  | .Constant x => x = w.zeroItem
  | .Many cells => cells.val = [] ∧ w.zeroItem = .EmptyList
  | .One _ => False

theorem on_empty (yes : w.zero = true) {choice : evaluation.Selection}
    (h : Choice w ([] : List α) f choice) :
    EmptySelection w choice ∧ Publishes w w.zeroItem := by
  cases h with
  | constant l body =>
    rw [EmptySelection,zeroItem,body]
    refine ⟨rfl,?_⟩
    intro s ha
    obtain ⟨t,ctx,entry⟩ := enter (cells := []) yes ha
    exact ⟨t,entry.finish _ _ (by rw [Invocation.body,body]; exact literal_count l ctx [] t),entry.silent⟩
  | one n x _ src =>
    have no := List.sublist_nil.mp (src.original yes)
    contradiction
  | many n ys sub body src eq =>
    have empty : ys = [] := List.sublist_nil.mp (src.original yes)
    subst ys
    rw [EmptySelection,zeroItem,body]
    refine ⟨⟨eq,rfl⟩,?_⟩
    intro s ha
    obtain ⟨t,ctx,entry⟩ := enter (cells := []) yes ha
    obtain ⟨a,alloc,ok,_⟩ := entry.source _ src.1 (.collector []) (src.map (fun _ => 0)).2
    obtain ⟨u,run,quiet⟩ := empty_collector entry.silent alloc.1 alloc.2
    exact ⟨u,entry.finish _ _ (by rw [Invocation.body,body]; exact ok _ _ run),quiet⟩

end Execution.Invocation
end RustM2
