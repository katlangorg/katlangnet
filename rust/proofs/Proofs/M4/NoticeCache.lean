import Proofs.M4.NoticeKeys

/-! A cached ordinary index names one slice with distinct keys.
Fresh inserts append the very keys stored in the omission table. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

abbrev Group := rewrite.forward.Ordinary
abbrev Cache := scope.Index Group

def Keyed (xs : List Item) (t : Registry) : Prop :=
  ∃ keys : Names, xs.map (·.unless) = keys.map some ∧ keys.Nodup ∧ Tracks t (· ∈ keys)

def Shared (os : Omissions) (r : Group) : Prop :=
  r.first.val ≤ os.val.length ∧ ∃ xs tail : List Item,
    os.val.drop r.first.val = xs ++ tail ∧ r.first.val + xs.length = r.end.val ∧ Keyed xs r.names

def Cached (os : Omissions) (c : Cache) : Prop :=
  ∀ r ∈ c.entries.val, Shared os r

def Backed (s : scope.Scopes) (a : rewrite.Rewrites) : Prop :=
  Indexed s a.issues a.omissions ∧ Cached a.omissions a.ordinary

def Collected (start os : Omissions) (names : Registry) : Prop :=
  names.entries.val.length ≤ os.val.length ∧
    ∃ xs, os.val = start.val ++ xs ∧ Keyed xs names

variable {os os' start : Omissions} {names newNames : Registry} {c c' : Cache}

theorem Cached.extend (previous : Cached os c) {xs} (added : os'.val = os.val ++ xs) :
    Cached os' c := by
  intro r h
  obtain ⟨le,ys,tail,read,length,keys⟩ := previous _ h
  refine ⟨by rw [added,List.length_append]; omega,ys,tail ++ xs,?_,length,keys⟩
  rw [added,List.drop_append_of_le_length le,read,List.append_assoc]

theorem Cached.get (cache : Cached os c) {i j r}
    (call : scope.Index.get c i j = .ok (some r)) : Shared os r := by
  rw [scope.Index.get] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call
  rw [RustM4.fetch,RustM2.deref_val] at call
  exact cache r (List.mem_of_getElem? (Result.ok_injective call))

theorem Cached.store (cache : Cached os c) {i j r fresh}
    (valid : Shared os r) (call : scope.Index.insert c i j r = .ok (fresh,c')) : Cached os c' := by
  rw [scope.Index.insert] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨⟨_,_⟩,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    intro x h
    change x ∈ v.val at h
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at h
    exact h.elim (cache x) (fun same => same.symm ▸ valid)
  cases Result.ok_injective call
  exact cache

theorem Collected.empty (start : Omissions) (call : scope.Index.new Unit = .ok names) :
    Collected start start names := by
  obtain ⟨fresh,empty⟩ := Tracks.empty call
  exact ⟨by simp [empty],[],by simp,[],rfl,by simp,fresh.change (by simp)⟩

theorem Collected.next (earlier : Collected start os names) {k i fresh}
    (absent : scope.Index.get names k 0#usize = .ok none)
    (write : scope.Index.insert names k 0#usize () = .ok (fresh,newNames))
    (append : alloc.vec.Vec.push os ⟨i,false,some k⟩ = .ok os') :
    Collected start os' newNames := by
  obtain ⟨few,xs,added,keys,same,unique,tracked⟩ := earlier
  have grow := Host.pushedAny append
  have bound := os'.property
  rw [grow,List.length_append,List.length_singleton] at bound
  obtain ⟨updated,_,size⟩ := tracked.store (by omega) write
  have notin : k ∉ keys := by
    intro old
    rw [tracked.get,ite_eq_left old] at absent
    cases Result.ok_injective absent
  refine ⟨by rw [grow,List.length_append,List.length_singleton]; omega,
    xs ++ [⟨i,false,some k⟩],by rw [grow,added,List.append_assoc],
    keys ++ [k],by simp [same],?_,updated.change (by simp)⟩
  refine List.nodup_append.mpr ⟨unique,by simp,?_⟩
  intro a h b mem eq
  have same := List.mem_singleton.mp mem
  exact notin ((eq.trans same) ▸ h)

theorem Collected.shared (h : Collected start os names) :
    Shared os ⟨alloc.vec.Vec.len start,alloc.vec.Vec.len os,names⟩ := by
  obtain ⟨_,xs,added,keys⟩ := h
  exact ⟨by simp [added],xs,[],by simp [added],by simp [added],keys⟩

end RustM4.Reporting.Forward
