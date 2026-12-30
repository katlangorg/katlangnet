import Proofs.M4.SourceWaitingSources

/-! A visit belongs to its importer. A completion also refers to
the new child, whose unit was allocated later than every unit in
the saved tail. Closing it cannot close an ancestor in that tail. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

def ownerOf : Step → graph.Unit
  | .Visit c _ => c.owner
  | .Complete r _ _ => r.context.owner

def refers (x : Step) (j : graph.Unit) :=
  ownerOf x = j ∨ closingUnit x = some j

def LiveUnit (l : Loader) (j : graph.Unit) :=
  Unspliced l j ∧ (j = 0#usize ∨ ∃ s, Recorded l.state j s)

structure Frames (l : Loader) (todo : List Step) : Prop where
  live : ∀ x ∈ todo, ∀ j, refers x j → LiveUnit l j
  other : ∀ x ∈ todo, closingUnit x ≠ some (ownerOf x)
  order : todo.Pairwise (fun x y => ∀ j, refers y j → closingUnit x ≠ some j)

variable {l k : Loader} {x : Step} {todo : List Step} {j : graph.Unit}

theorem LiveUnit.bound (active : LiveUnit l j) : j.val ≤ l.state.sources.val.length := by
  rcases active.2 with zero | ⟨_,entry⟩
  · simp [zero]
  have low := (List.getElem?_eq_some_iff.mp entry.2).choose
  omega

theorem LiveUnit.kept (active : LiveUnit l j) (later : RetainedBy l k x)
    (other : closingUnit x ≠ some j) : LiveUnit k j := by
  refine ⟨later.events j active.1 other,?_⟩
  rcases active.2 with zero | ⟨s,entry⟩
  · exact .inl zero
  obtain ⟨t,read,_⟩ := later.sources j s entry
  exact .inr ⟨t,read⟩

theorem Frames.tail (frames : Frames l (x :: todo)) (later : RetainedBy l k x) :
    Frames k todo := by
  obtain ⟨avoid,order⟩ := List.pairwise_cons.mp frames.order
  refine ⟨?_,fun y mem => frames.other y (List.mem_cons_of_mem _ mem),order⟩
  intro y mem i use
  exact (frames.live y (List.mem_cons_of_mem _ mem) i use).kept later (avoid y mem i use)

theorem Frames.visits (frames : Frames l todo) (c : Context) (xs : List modules.discover.Load)
    (owner : LiveUnit l c.owner) : Frames l (Loading.visits c xs ++ todo) := by
  induction xs with
  | nil => exact frames
  | cons a xs ih =>
    refine ⟨?_,?_,List.pairwise_cons.mpr ⟨(by intro y mem i use eq; cases eq),ih.order⟩⟩
    · intro y mem i use
      rcases List.mem_cons.mp mem with rfl | old
      · rcases use with rfl | impossible
        · exact owner
        cases impossible
      exact ih.live y old i use
    intro y mem
    rcases List.mem_cons.mp mem with rfl | old
    · intro eq
      cases eq
    exact ih.other y old

theorem Frames.complete {r : Request} {u : graph.Unit} (errors : Usize)
    (frames : Frames l (.Visit r.context r.literal :: todo))
    (later : RetainedBy l k (.Visit r.context r.literal))
    (greater : l.state.sources.val.length < u.val)
    (active : LiveUnit k u) : Frames k (.Complete r u errors :: todo) := by
  have tail := frames.tail later
  have apart : ∀ y ∈ Step.Visit r.context r.literal :: todo,
      ∀ i, refers y i → closingUnit (.Complete r u errors) ≠ some i := by
    intro y mem i use eq
    cases Option.some.inj eq
    exact Nat.not_lt_of_ge (frames.live y mem u use).bound greater
  have parent := frames.live _ (List.mem_cons_self ..) _ (.inl rfl)
  refine ⟨?_,?_,List.pairwise_cons.mpr
    ⟨fun y mem => apart y (List.mem_cons_of_mem _ mem),tail.order⟩⟩
  · intro y mem i use
    rcases List.mem_cons.mp mem with rfl | old
    · rcases use with rfl | hit
      · exact parent.kept later (by intro eq; cases eq)
      cases Option.some.inj hit
      exact active
    exact tail.live y old i use
  intro y mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact apart _ (List.mem_cons_self ..) _ (.inl rfl)
  exact tail.other y old

end RustM4.SourceAdmission.SourceBranches
