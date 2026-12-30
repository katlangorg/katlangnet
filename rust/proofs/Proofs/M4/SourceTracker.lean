import Proofs.M4.AssignedConflict
import Proofs.M4.SourceSequence

/-! A successful put preserves earlier labels, including on an index
hit at full capacity. A miss supplies its own space witness through
the successful push. No extra storage premise is needed to interpret
the returned tracker. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys
open Ownership (Aligned Entry)

private theorem catalogued {c d : catalog.Catalog} {k : catalog.Key} {x fresh}
    (ok : RustM3.Names.Indexed c)
    (call : catalog.Catalog.intern c k = .ok ((x,fresh),d)) :
    RustM3.Names.Indexed d ∧ d.keys.val[x.val]? = some k ∧
      (if fresh then k ∉ c.keys.val ∧ x.val = c.keys.val.length ∧ d.keys.val = c.keys.val ++ [k]
       else d = c) := by
  obtain ⟨o,read,hit⟩ := RustM3.Names.find ok k
  have step := call
  rw [catalog.Catalog.intern,read,bind_ok] at step
  cases o with
  | some id =>
    cases Result.ok_injective step
    exact ⟨ok,hit,rfl⟩
  | none =>
    obtain ⟨v,push,_⟩ := returned step
    have room := v.property
    rw [Access.Root.appended push,List.length_append,List.length_singleton] at room
    obtain ⟨_,_,_,run,all⟩ := RustM3.Names.intern ok k room
    cases Result.ok_injective (run.symm.trans call)
    exact all

private theorem inserted {s t : scope.Index Usize} {tag i x fresh}
    (ok : Aligned s) (put : scope.Index.insert s tag i x = .ok (fresh,t)) :
    Aligned t ∧ (∃ y, Entry t tag i y) ∧
      (∀ a b y, Entry s a b y → Entry t a b y) ∧
      ∀ a b y, Entry t a b y → Entry s a b y ∨ (a = tag ∧ b = i ∧ y = x) := by
  obtain ⟨k,pack,left,right⟩ := Ownership.pair tag i
  have step := put
  rw [scope.Index.insert,pack,bind_ok] at step
  obtain ⟨⟨⟨id,b⟩,c⟩,added,step⟩ := returned step
  obtain ⟨_,read,change⟩ := catalogued ok.keys added
  cases b with
  | false =>
    change c = s.keys at change
    subst c
    cases Result.ok_injective step
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [ok.size] at low
    exact ⟨ok,⟨_,_,_,read,left,right,List.getElem?_eq_getElem low⟩,fun _ _ _ h => h,
      fun _ _ _ h => .inl h⟩
  | true =>
    obtain ⟨v,push,endPut⟩ := returned step
    cases Result.ok_injective endPut
    have room := v.property
    rw [Access.Root.appended push,List.length_append,List.length_singleton] at room
    obtain ⟨_,_,run,good,_,more⟩ := Ownership.insert ok tag i x room
    cases Result.ok_injective (put.symm.trans run)
    obtain ⟨_,entry⟩ := more
    exact ⟨good,⟨x,(entry _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩,
      fun a b y h => (entry a b y).mpr (.inl h),fun a b y => (entry a b y).mp⟩

theorem put {g : graph.Graph} {acc : Slice host.Access} {s t : admission.written.Shapes}
    {tag i k} (sound : Sound g acc s) (fields : Described g acc s tag i k)
    (run : admission.written.Shapes.put s tag i k = .ok t) :
    Sound g acc t ∧ Includes s t ∧ Known t tag i := by
  rw [admission.written.Shapes.put] at run
  obtain ⟨⟨⟨x,b⟩,c⟩,call,run⟩ := returned run
  obtain ⟨⟨_,index⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨valid,atKey,grow⟩ := catalogued sound.catalog.listed call
  obtain ⟨aligned,now,keep,origin⟩ := inserted sound.catalog.addresses write
  have more : Includes s ⟨c,index⟩ := keep
  refine ⟨⟨⟨valid,aligned⟩,?_⟩,more,now⟩
  intro u j y hit
  rcases origin u j y hit with old|⟨rfl,rfl,rfl⟩
  · obtain ⟨key,held,spec⟩ := sound.accurate _ _ _ old
    refine ⟨key,⟨hit,?_⟩,fun l h => spec l (more.mark h)⟩
    change c.keys.val[y.val]? = some key
    split at grow
    · rw [grow.2.2,List.getElem?_append_left (List.getElem?_eq_some_iff.mp held.2).choose]
      exact held.2
    rw [grow]
    exact held.2
  exact ⟨k,⟨hit,atKey⟩,fun l h => fields l (more.mark h)⟩

end RustM4.SourceAdmission.Tracker
