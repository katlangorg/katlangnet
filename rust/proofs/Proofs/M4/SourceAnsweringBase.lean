import Proofs.M4.SettlementKeys
import Proofs.M4.RootPromote
import Proofs.M4.SourceRecordingBuilder
import Proofs.M4.SourceRecordingCopies
import Proofs.M4.SourceLocatingLow
import Proofs.M4.SearchOffers
import Proofs.M4.PostedIndex

/-! Reads, writes and stack steps that the proof about saved answers uses. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root

variable {s : scope.Scopes} {f : «structure».Facts}

theorem summary_iff {i : graph.Instance} {a} :
    «structure».Facts.summary f i = .ok a ↔ f.summaries.val[i.val]? = some a := by
  simp only [«structure».Facts.summary,fetch,deref_val,bind_ok]
  cases f.summaries.val[i.val]? <;> simp

theorem reference_iff {n : graph.Node} {r} :
    «structure».Facts.reference f n = .ok r ↔ f.references.val[n.val]? = some r := by
  simp only [«structure».Facts.reference,fetch,deref_val,bind_ok]
  cases f.references.val[n.val]? <;> simp

theorem level_iff {i : graph.Instance} {l} :
    scope.Scopes.level s i = .ok l ↔ s.levels.val[i.val]? = some l := by
  simp only [scope.Scopes.level,fetch,deref_val,bind_ok]
  cases s.levels.val[i.val]? <;> simp

theorem site_iff {n : graph.Node} {o : scope.Occurrence} :
    scope.Scopes.site s n = .ok (some o) ↔ s.sites.val[n.val]? = some (some o) := by
  simp only [scope.Scopes.site,fetch,deref_val,bind_ok]
  cases s.sites.val[n.val]? with
  | none => simp
  | some x => cases x <;> simp

theorem item_read {α : Type} {xs : alloc.vec.Vec α} {i : Usize} {o : Option α}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) (alloc.vec.Vec.deref xs)
      i = .ok o) : xs.val[i.val]? = o := by
  simpa only [fetch,deref_val,Result.ok.injEq] using run

theorem next_mem {α : Type} {it j : core.slice.iter.Iter α} {x : α}
    (run : core.slice.iter.IteratorSliceIter.next it = .ok (some x,j)) :
    x ∈ it.slice.val ∧ j.slice = it.slice := by
  unfold core.slice.iter.IteratorSliceIter.next at run
  split at run <;> cases Result.ok_injective run
  exact ⟨List.getElem_mem _,rfl⟩

/-- A step of an iterator over the rest `xs`. -/
theorem next_rest {α : Type} {it j : core.slice.iter.Iter α} {xs : List α} {o : Option α}
    (rest : Rest it xs) (run : core.slice.iter.IteratorSliceIter.next it = .ok (o,j)) :
    (o = none ∧ xs = []) ∨ ∃ x ys, o = some x ∧ xs = x::ys ∧ Rest j ys := by
  cases xs with
  | nil =>
    rw [exhausted rest] at run
    cases Result.ok_injective run
    exact .inl ⟨rfl,rfl⟩
  | cons x ys =>
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [get] at run
    cases Result.ok_injective run
    exact .inr ⟨x,ys,rfl,rfl,later⟩

/-- A returned push had room. -/
theorem stack_pushed {α : Type} {s t : walk.Pending α} {xs : List α} {x : α}
    (state : Stack s xs) (call : walk.Pending.push s x = .ok t) : Stack t (x::xs) := by
  by_cases room : xs.length < Usize.max
  · obtain ⟨w,run,next⟩ := state.push x room
    cases Result.ok_injective (run.symm.trans call)
    exact next
  exfalso
  have size := RustM3.Slots.size state
  have most := s.slots.property
  have cap : s.cursor.val ≤ Usize.max := by scalar_tac
  have none_ : s.slots.val[s.cursor.val]? = none := List.getElem?_eq_none (by
    have : s.slots.val.length ≤ Usize.max := most
    omega)
  have long : ¬s.slots.val.length < Usize.max := by
    obtain ⟨tail,data⟩ := RustM3.Slots.data state
    have := congrArg List.length data
    simp only [List.length_append,List.length_reverse] at this
    omega
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      s.slots.slice s.cursor =
      .ok (s.slots.val[s.cursor.val]?,s.slots.slice.set_opt s.cursor) := RustM3.update _ _
  unfold walk.Pending.push at call
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit,none_,
    RustM3.Slots.untouched] at call
  obtain ⟨v,push,_⟩ := returned call
  have grown := congrArg List.length (Host.pushedAny push)
  have cap : v.val.length ≤ Usize.max := v.property
  simp only [List.length_append,List.length_singleton] at grown
  omega

theorem stack_popped {α : Type} {s t : walk.Pending α} {xs : List α} {x : Option α}
    (state : Stack s xs) (call : walk.Pending.pop s = .ok (x,t)) :
    (x = none ∧ xs = [] ∧ Stack t []) ∨ ∃ y ys, x = some y ∧ xs = y::ys ∧ Stack t ys := by
  cases xs with
  | nil =>
    cases Result.ok_injective (state.nil.symm.trans call)
    exact .inl ⟨rfl,rfl,state⟩
  | cons y ys =>
    obtain ⟨w,run,next⟩ := state.pop
    cases Result.ok_injective (run.symm.trans call)
    exact .inr ⟨y,ys,rfl,rfl,next⟩

private theorem eq_key {k l : catalog.Key} (s : k.symbols.val = l.symbols.val)
    (c : k.coefficients.val = l.coefficients.val) : k = l := by
  apply RustM3.Names.identical
  simp [RustM3.Names.rank,s,c]

/-- The value of a replaced entry. Every other entry stays. -/
theorem get_replaced {α : Type} {x y : scope.Index α} {i j : Usize} {v : α} (h : Aligned x)
    (call : scope.Index.replace x i j v = .ok y) (a b : Usize) :
    scope.Index.get y a b = if a = i ∧ b = j then .ok (some v) else scope.Index.get x a b := by
  have good := h.replaced call
  obtain ⟨k,pack,sym,co⟩ := pair i j
  obtain ⟨o,read,hit⟩ := RustM3.Names.find h.keys k
  have law : ∀ a b z, Entry y a b z ↔ if a = i ∧ b = j then z = v else Entry x a b z := by
    rw [scope.Index.replace,pack,bind_ok] at call
    cases o with
    | some id =>
      change x.keys.keys.val[id.val]? = some k at hit
      have low := (List.getElem?_eq_some_iff.mp hit).choose
      rw [h.size] at low
      have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
          x.entries.slice id = .ok (x.entries.val[id.val]?,x.entries.slice.set_opt id) :=
        RustM3.update _ _
      simp only [catalog.Catalog.intern,read,bind_ok,uncurry_apply_pair,Bool.false_eq_true,
        ↓reduceIte,lift,alloc.vec.Vec.deref_mut,get,List.getElem?_eq_getElem low] at call
      cases Result.ok_injective call
      intro a b z
      have put : ∀ n : Nat, (RustM3.write x.entries id v).val[n]? =
          if n = id.val then some v else x.entries.val[n]? := by
        intro n
        rw [RustM3.write_val,List.getElem?_set]
        by_cases eq : id.val = n
        · subst eq
          simp [low]
        · simp [eq,Ne.symm eq]
      constructor
      · rintro ⟨u,key,found,f,g,value⟩
        change (RustM3.write x.entries id v).val[u]? = some z at value
        rw [put] at value
        split
        next same =>
          obtain ⟨rfl,rfl⟩ := same
          have one := eq_key (sym.trans f.symm) (co.trans g.symm)
          subst key
          have at_ : u = id.val := (List.Nodup.getElem?_inj
            (List.getElem?_eq_some_iff.mp found).choose h.keys.unique).mp (found.trans hit.symm)
          rw [ite_eq_left at_] at value
          exact (Option.some.inj value).symm
        next other =>
          have apart : u ≠ id.val := by
            intro eq
            rw [eq] at found
            cases Option.some.inj (found.symm.trans hit)
            rw [sym] at f
            simp only [List.cons.injEq,and_true] at f
            exact other ⟨f.1.symm,f.2.symm⟩
          rw [ite_eq_right apart] at value
          exact ⟨u,key,found,f,g,value⟩
      · split
        next same =>
          obtain ⟨rfl,rfl⟩ := same
          rintro rfl
          exact ⟨id,k,hit,sym,co,by
            change (RustM3.write x.entries id z).val[id.val]? = some z
            rw [put,ite_eq_left rfl]⟩
        next other =>
          rintro ⟨u,key,found,f,g,value⟩
          have apart : u ≠ id.val := by
            intro eq
            rw [eq] at found
            cases Option.some.inj (found.symm.trans hit)
            rw [sym] at f
            simp only [List.cons.injEq,and_true] at f
            exact other ⟨f.1.symm,f.2.symm⟩
          exact ⟨u,key,found,f,g,by
            change (RustM3.write x.entries id v).val[u]? = some z
            rw [put,ite_eq_right apart]
            exact value⟩
    | none =>
      obtain ⟨⟨⟨u,fresh⟩,keys⟩,insert,call⟩ := returned call
      cases fresh with
      | false =>
        simp only [catalog.Catalog.intern,read,bind_ok] at insert
        obtain ⟨_,_,insert⟩ := returned insert
        obtain ⟨_,_,insert⟩ := returned insert
        obtain ⟨_,_,insert⟩ := returned insert
        cases Result.ok_injective insert
      | true =>
        obtain ⟨vs,write,call⟩ := returned call
        cases Result.ok_injective call
        have step : scope.Index.insert x i j v = .ok (true,{ keys := keys, entries := vs }) := by
          simp only [scope.Index.insert,pack,insert,bind_ok,uncurry_apply_pair,↓reduceIte,write]
        have room := vs.property
        rw [Access.Root.appended write,List.length_append] at room
        obtain ⟨_,_,entry,_,new,more⟩ := Ownership.insert h i j v (by simp at room; omega)
        cases Result.ok_injective (entry.symm.trans step)
        have fresh := new.mp rfl
        intro a b z
        have all := more.2 a b z
        rw [all]
        split
        next same =>
          obtain ⟨rfl,rfl⟩ := same
          exact ⟨fun h => h.elim (fun e => (fresh ⟨_,e⟩).elim) (·.2.2),
            fun h => .inr ⟨rfl,rfl,h⟩⟩
        next other =>
          exact ⟨fun h => h.elim id (fun e => (other ⟨e.1,e.2.1⟩).elim),.inl⟩
  obtain ⟨out,get,exactly⟩ := Ownership.indexed good a b
  rw [get]
  split
  next same =>
    have hit := (exactly v).mpr ((law a b v).mpr (by rw [ite_eq_left same]))
    rw [hit]
  next other =>
    obtain ⟨old,was,rule⟩ := Ownership.indexed h a b
    rw [was]
    have same : ∀ z, out = some z ↔ old = some z := fun z => by
      rw [exactly z,rule z,law a b z,ite_eq_right other]
    cases out with
    | none =>
      cases old with
      | none => rfl
      | some z => exact absurd ((same z).mpr rfl) (by simp)
    | some z => rw [(same z).mp rfl]

/-- A new entry, or the old table. -/
theorem entry_inserted {α : Type} {x y : scope.Index α} {i j : Usize} {v : α} {fresh : Bool}
    (h : Aligned x) (call : scope.Index.insert x i j v = .ok (fresh,y)) :
    Aligned y ∧ ∀ a b z, Entry y a b z → Entry x a b z ∨ (a = i ∧ b = j ∧ z = v) := by
  refine ⟨h.inserted call,?_⟩
  obtain ⟨k,pack,_,_⟩ := pair i j
  obtain ⟨o,read,_⟩ := RustM3.Names.find h.keys k
  cases o with
  | some id =>
    simp [scope.Index.insert,pack,catalog.Catalog.intern,read] at call
    obtain ⟨_,rfl⟩ := call
    exact fun _ _ _ old => .inl old
  | none =>
    have step := call
    simp only [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read] at step
    obtain ⟨⟨⟨_,_⟩,_⟩,inside,_⟩ := returned step
    obtain ⟨w,push,_⟩ := returned inside
    have room := w.property
    rw [Access.Root.appended push,List.length_append,h.size] at room
    obtain ⟨_,_,entry,_,_,more⟩ := Ownership.insert h i j v (by simp at room; omega)
    cases Result.ok_injective (entry.symm.trans call)
    cases fresh with
    | true => exact fun a b z => (more.2 a b z).mp
    | false =>
      change y = x at more
      subst y
      exact fun _ _ _ old => .inl old

end RustM4.Configured.SourceAnswering
