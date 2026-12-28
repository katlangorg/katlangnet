import Proofs.M4.EmptyNetwork
import Proofs.M4.Transfer

/-! During collection every accepted need is still pending. A name key
denotes one lexical binding, including when several sites request it. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {f : Flow} {xs : List Job} {paths : Site}

structure Numbered (f : Flow) (paths : Site) (xs : List Job) : Prop where
  route : Routed (graphAt f paths)
  progress : Current (graphAt f paths) f xs
  waiting : ∀ i n, Holds f.sets.val i n → (i,n) ∈ xs
  numbered : ∀ n k, Known f.distinct n k → k.val < f.distinct.entries.val.length
  ticket : ∀ i k, Entry f.accepted i k () → k.val < f.distinct.entries.val.length

structure Collecting (f : Flow) (paths : Site) (xs : List Job) : Prop
    extends Numbered f paths xs where
  count : f.distinct.entries.val.length ≤ f.accepted.entries.val.length

theorem Numbered.frontier (h : Numbered f paths xs) : Frontier (graphAt f paths) f xs :=
  ⟨h.progress,fun _ _ h => h,fun i n held => .inl (h.waiting i n held)⟩

theorem Collecting.initial {n : Nat} (h : Planned n f) (sz : f.levels.links.val.length = n)
    (tree : Tree f.levels paths) (blank : Unused f) :
    Collecting f paths [] := by
  obtain ⟨route,ready⟩ := blank.initialize h sz tree
  refine ⟨⟨route,ready.toCurrent,?_,?_,?_⟩,by simp [blank.codes]⟩
  · rintro i n ⟨p,read,mem⟩
    have clean := h.every sz p (List.mem_of_getElem? read)
    simp [clean.1.1] at mem
  · simp [Known,Entry,blank.codes]
  simp [Entry,blank.tests]

variable {t : Map} {n : Need} {k : Usize}

structure NewKey (f : Flow) (n : Need) (k : Usize) (t : Map) : Prop where
  index : Aligned t
  code : k.val = f.distinct.entries.val.length
  new : ¬ ∃ j, Known f.distinct n j
  size : t.entries.val.length = f.distinct.entries.val.length + 1
  extend : ∀ a h, Known t a h ↔ Known f.distinct a h ∨ a = n ∧ h = k

theorem NewKey.next (h : Collecting f paths xs) (new : NewKey f n k t) :
    Numbered {f with distinct := t} paths xs := by
  have preserve : ∀ a k, Known f.distinct a k → Known t a k :=
    fun a k old => (new.extend a k).mpr (.inl old)
  have different (a b : Need) (j : Usize) (x : Known t a j) (y : Known t b j) : a = b := by
    rcases (new.extend a j).mp x with p|⟨rfl,rfl⟩ <;>
      rcases (new.extend b j).mp y with q|⟨rfl,eq⟩
    · exact h.route.distinct _ _ j p q
    · subst j
      have := h.numbered _ _ p;have := new.code;omega
    · have := h.numbered _ _ q;have := new.code;omega
    rfl
  have stored (i : Slot) (a : Need) (j : Usize) (key : Known t a j) :
      Entry f.accepted i j () ↔ Holds f.sets.val i a := by
    rcases (new.extend a j).mp key with old|⟨rfl,rfl⟩
    · exact h.progress.stored _ _ _ old
    refine ⟨fun present => ?_,fun held => (new.new (h.route.keysOf _ _ held)).elim⟩
    have := h.ticket _ _ present
    have := new.code
    omega
  have found (i : Slot) (a : Need) (held : Holds f.sets.val i a) : ∃ j, Known t a j := by
    obtain ⟨j,old⟩ := h.route.keysOf i a held
    exact ⟨j,preserve _ _ old⟩
  have cur := h.progress
  refine ⟨⟨h.route.ancestry,h.route.captured,h.route.filters,h.route.readers,found,different⟩,
    ⟨⟨rfl,rfl,rfl,new.index,cur.index,cur.address,cur.counts,stored,fun _ _ held => .seed held,
      cur.fit,cur.storage⟩,cur.stack,cur.length,cur.tasks⟩,h.waiting,?_,?_⟩
  · intro a j known
    change j.val < t.entries.val.length
    rw [new.size]
    rcases (new.extend a j).mp known with old|⟨rfl,rfl⟩
    · exact Nat.lt_succ_of_lt (h.numbered _ _ old)
    rw [new.code]
    exact Nat.lt_succ_self _
  intro i j entry
  change j.val < t.entries.val.length
  rw [new.size]
  exact Nat.lt_succ_of_lt (h.ticket _ _ entry)

end RustM4.Access
