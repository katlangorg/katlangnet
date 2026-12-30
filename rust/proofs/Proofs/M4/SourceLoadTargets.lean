import Proofs.M4.ImportRelay
import Proofs.M4.OfferEntries

/-! A spelling in the loader registry determines both the canonical URL
and the resource slot. A later canonical spelling can already be an alias,
in which case the loader registers its aliases with the earlier target. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel modules.acquire

namespace SourceLoadTargets

open RustM2
open Ownership (Aligned Entry)

private def Registry (t : scope.Index Target) : Prop :=
  Aligned t ∧ ∀ key z, Entry t key 0#usize z → Entry t z.url 0#usize z

variable {t u : scope.Index Target} {z : Target} {fresh : Bool}

/-- On a lookup miss the successful catalog push supplies the space
needed for the insertion theorem. A repeated key needs no such bound. -/
private theorem on_miss (ok : Aligned t) (miss : ¬∃ v, Entry t z.url 0#usize v)
    (put : scope.Index.insert t z.url 0#usize z = .ok (fresh,u)) :
    Entry u z.url 0#usize z := by
  have room : t.entries.val.length < Usize.max := by
    obtain ⟨k,pack,s,c⟩ := Ownership.pair z.url 0#usize
    obtain ⟨o,read,hit⟩ := RustM3.Names.find ok.keys k
    cases o with
    | some id =>
      change t.keys.keys.val[id.val]? = some k at hit
      have inside := (List.getElem?_eq_some_iff.mp hit).choose
      rw [ok.size] at inside
      exact (miss ⟨_,_,_,hit,s,c,List.getElem?_eq_getElem inside⟩).elim
    | none =>
      rw [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read,bind_ok] at put
      obtain ⟨_,intern,_⟩ := returned put
      obtain ⟨_,push,_⟩ := returned intern
      exact ok.size ▸ Lookup.insert_capacity push
  obtain ⟨_,_,call,_,new,change⟩ := Ownership.insert ok z.url 0#usize z room
  cases Result.ok_injective (call.symm.trans put)
  rw [ite_eq_left (new.mpr miss)] at change
  exact (change.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)

/-- Each insertion either publishes a new canonical target or uses one
whose canonical entry is already present. Keep that entry for the aliases. -/
private theorem inserted {key : graph.Name} (state : Registry t)
    (put : scope.Index.insert t key 0#usize z = .ok (fresh,u))
    (known : Entry t z.url 0#usize z ∨ (key = z.url ∧ ¬∃ v, Entry t key 0#usize v)) :
    Registry u ∧ Entry u z.url 0#usize z := by
  obtain ⟨ok,frame⟩ := Lookup.entry_frame state.1 put
  have canonical : Entry u z.url 0#usize z := by
    rcases known with hit | ⟨rfl,miss⟩
    · exact (frame _ _ _).1 hit
    exact on_miss state.1 miss put
  refine ⟨⟨ok,?_⟩,canonical⟩
  intro i x mem
  rcases (frame _ _ _).2 mem with old | ⟨_,_,rfl⟩
  · exact (frame _ _ _).1 (state.2 _ _ old)
  exact canonical

private theorem aliases {it : Iter (Vec U16)} {xs : List (Vec U16)} {n n' : graph.Names}
    (rest : Rest it xs) (state : Registry t) (hit : Entry t z.url 0#usize z)
    (run : Loader.new_loop0_loop0 it n t z = .ok (n',u)) : Registry u := by
  induction xs generalizing it n t with
  | nil =>
    rw [Loader.new_loop0_loop0,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact state
  | cons a xs ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    rw [Loader.new_loop0_loop0,get,bind_ok] at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,put,run⟩ := returned run
    obtain ⟨next,canonical⟩ := inserted state put (.inl hit)
    exact ih tail next canonical run

private theorem resources {it : Cursor modules.source.Resource} {xs : List modules.source.Resource}
    {g a c g' a' c'} (rest : Rest it.iter xs) (len : it.count.val + xs.length ≤ Usize.max)
    (state : Registry t) (run : Loader.new_loop0 it g t a c = .ok (g',u,a',c')) :
    Registry u := by
  induction xs generalizing it g t a c with
  | nil =>
    rw [Loader.new_loop0,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact state
  | cons r xs ih =>
    obtain ⟨j,get,tail,count⟩ := RustM4.advance (it := it) rest len
    rw [List.length_cons] at len
    rw [Loader.new_loop0,get,bind_ok] at run
    obtain ⟨⟨url,_⟩,_,run⟩ := returned run
    obtain ⟨answer,lookup,run⟩ := returned run
    obtain ⟨target,chosen,run⟩ := returned run
    obtain ⟨⟨_,_⟩,put,run⟩ := returned run
    obtain ⟨prior,read,spec⟩ := Ownership.indexed state.1 url 0#usize
    have eq := Result.ok_injective (read.symm.trans lookup)
    subst prior
    have known : Entry t target.url 0#usize target ∨
        (url = target.url ∧ ¬∃ v, Entry t url 0#usize v) := by
      cases answer with
      | some old =>
        cases Result.ok_injective chosen
        exact .inl (state.2 url _ ((spec _).mp rfl))
      | none =>
        cases Result.ok_injective chosen
        refine .inr ⟨rfl,?_⟩
        rintro ⟨v,present⟩
        cases (spec v).mpr present
    obtain ⟨next,canonical⟩ := inserted state put known
    obtain ⟨_,start,run⟩ := returned run
    rw [core.slice.Slice.iter] at start
    cases Result.ok_injective start
    obtain ⟨⟨_,_⟩,loop,run⟩ := returned run
    have done := aliases (Lowering.iterates r.aliases) next canonical loop
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact ih tail (by omega) done run

end SourceLoadTargets

open SourceLoadTargets

/-- Looking up any registered target by its own URL recovers that exact
target, including the slot chosen when the URL was first registered. -/
theorem source_target_canonical {g h : graph.Graph} {cfg : Settings}
    {table : modules.source.Inputs} {l : Loader} (call : Loader.new g cfg table = .ok (l,h)) :
    ∀ key t, Ownership.Entry l.targets key 0#usize t →
      Ownership.Entry l.targets t.url 0#usize t := by
  obtain ⟨t,first,ok,_,empty⟩ := Ownership.empty Target
  have initial : Registry t := by
    refine ⟨ok,?_⟩
    intro key z hit
    cases (empty key 0#usize z).mpr hit
  simp only [Loader.new,first,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_,_,_⟩,run,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only [walk.Pending.new,modules.source.Modules.new,bind_ok] at call
  cases Result.ok_injective call
  exact (resources (it := Lowering.enumerated table.resources)
    (Lowering.iterates _) (by simp [Lowering.enumerated]) initial run).2

end RustM4.SourceAdmission
