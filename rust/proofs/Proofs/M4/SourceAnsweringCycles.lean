import Proofs.M4.SourceAnsweringProcess

/-! The passes over cycles and over unresolved markers keep the invariant. They
settle a direct namespace only for a body that still waits, or write the body
itself again. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {g : graph.Graph} {s t : scope.Scopes} {W : World} {f x : Facts}
  {i : graph.Instance} {q w : Queue}

/-- A body whose direct namespace waits or is the body itself. -/
private def Loose (f : Facts) (i : graph.Instance) : Prop :=
  ∃ a, f.summaries.val[i.val]? = some a ∧ (a.direct = .Pending ∨ a.direct = .Known i)

/-- The body may become its own direct namespace. -/
private theorem settled {a b : Summary} {back : Summary → Facts}
    (edit : Facts.edit f i = .ok (a,back)) (loose : Loose f i)
    (same : b.providers = a.providers ∧ b.closed = a.closed ∧ b.row = a.row)
    (direct : b.direct = .Known i) : Turned g W f i (back b) := by
  obtain ⟨read,eq⟩ := Lookup.Census.edited edit b
  obtain ⟨a',read',waits⟩ := loose
  cases Option.some.inj (read'.symm.trans read)
  have low := (List.getElem?_eq_some_iff.mp read).1
  rw [eq]
  refine ⟨rfl,rfl,rfl,rfl,fun _ => rfl,?_,a,b,read,?_,same.1,same.2.1,same.2.2,?_,?_,?_,?_⟩
  · intro n other
    dsimp only
    rw [RustM3.write_val,List.getElem?_set_ne (Ne.symm other)]
  · dsimp only
    rw [RustM3.write_val,List.getElem?_set_self low]
  · intro other
    rcases waits with eq | eq
    · exact absurd eq other
    · rw [eq,direct]
  · intro eq
    rw [direct] at eq
    cases eq
  · exact fun _ => .inr direct
  · intro c _ eq
    rw [direct] at eq
    cases eq
    exact .inl rfl

private theorem Loose.calm (h : Loose f i) (k : Calm f x) : Loose x i := by
  obtain ⟨a,read,waits⟩ := h
  obtain ⟨b,new,eq⟩ := k.symm.sum read
  simp only [core,Prod.mk.injEq] at eq
  exact ⟨b,new,eq.2.2.2.2.2.2 ▸ waits⟩

private theorem Loose.turned {j : graph.Instance} (h : Loose f i) (k : Turned g W f j x)
    (self : ∀ b, x.summaries.val[j.val]? = some b → b.direct = .Known j) : Loose x i := by
  by_cases eq : i.val = j.val
  · obtain ⟨a,b,_,read,_⟩ := k.own
    have same : i = j := UScalar.eq_of_val_eq eq
    subst same
    exact ⟨b,read,.inr (self b read)⟩
  · obtain ⟨a,read,waits⟩ := h
    have sums := k.sums i.val eq
    rw [read,Option.map_some] at sums
    obtain ⟨b,new,same⟩ := Option.map_eq_some_iff.mp sums
    simp only [core,Prod.mk.injEq] at same
    exact ⟨b,new,same.2.2.2.2.2.2 ▸ waits⟩

/-- A mode that settles direct namespaces finds the bodies of its path waiting. -/
private def Pathed (mode : Path) (f : Facts) (ps : List (graph.Instance × Bool)) : Prop :=
  ∀ p ∈ ps, mode = .Direct ∨ mode = .DirectReceiver → Loose f p.1

private theorem waits {n : Next} {mode : Path} (fits : mode = .Direct ∨ mode = .DirectReceiver)
    (run : successor f g i mode = .ok (some n)) : Loose f i := by
  unfold successor at run
  rcases fits with rfl | rfl
  · simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨a,read,run⟩ := returned run
    refine ⟨a,summary_iff.mp read,.inl ?_⟩
    cases guard : a.guard <;> simp [guard] at run
    cases direct : a.direct <;> simp [direct] at run
    rfl
  · simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at run
    unfold direct_expansion at run
    obtain ⟨a,read,run⟩ := returned run
    refine ⟨a,summary_iff.mp read,.inl ?_⟩
    cases direct : a.direct <;> simp [direct] at run
    rfl

private theorem walks (g : graph.Graph) (s : scope.Scopes) (f : Facts) (mode : Path) :
    ∀ ms (path : walk.Pending (graph.Instance × Bool)) i, ∀ ps, Stack path ps →
      Pathed mode f ps → Returns (fun p => ∃ qs, Stack p.2.1 qs ∧ Pathed mode f qs)
        (visit_loop0 g s f ms mode path i) := by
  apply visit_loop0.fixpoint_induct g s f mode
    (motive := fun loop => ∀ ms (path : walk.Pending (graph.Instance × Bool)) i, ∀ ps,
      Stack path ps → Pathed mode f ps →
        Returns (fun p => ∃ qs, Stack p.2.1 qs ∧ Pathed mode f qs) (loop ms path i))
  · frame_admissible
  intro loop ih ms path i ps stack good p run
  dsimp only at run
  obtain ⟨c,_,run⟩ := returned run
  cases c with
  | Visiting | Done =>
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at run
    cases Result.ok_injective run
    exact ⟨ps,stack,good⟩
  | Fresh =>
    simp only [bind_ok,↓reduceIte] at run
    obtain ⟨o,next,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨ps,stack,good⟩
    | some n =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      refine ih _ _ _ _ (stack_pushed stack push) ?_ p run
      intro r hit
      rcases List.mem_cons.mp hit with rfl | old
      · exact fun fits => waits fits next
      · exact good r old

private theorem unwinds (s : scope.Scopes) (repeated : Bool) :
    ∀ (path : walk.Pending (graph.Instance × Bool)) f q marks mode, ∀ ps, Stack path ps →
      Pathed mode f ps → Live g s W f q → Returns (fun p => Live g s W p.1 p.2.1)
        (visit_loop1 path s f q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ (path : walk.Pending (graph.Instance × Bool)) f q marks mode, ∀ ps,
      Stack path ps → Pathed mode f ps → Live g s W f q →
        Returns (fun p => Live g s W p.1 p.2.1) (loop path f q marks mode))
  · frame_admissible
  intro loop ih path f q marks mode ps stack good h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,pop,run⟩ := returned run
  rcases stack_popped stack pop with ⟨none_,_⟩ | ⟨r,rest,some_,eq,tail⟩
  · subst none_
    cases Result.ok_injective run
    exact h
  subst some_ eq
  have here := good r List.mem_cons_self
  have later : Pathed mode f rest := fun a hit => good a (List.mem_cons_of_mem r hit)
  have quiet : ∀ {y}, Calm f y → Pathed mode y rest ∧ Sound g s W y := fun calm =>
    ⟨fun a hit fits => (later a hit fits).calm calm,h.stage.sound.calm calm⟩
  obtain ⟨id,member⟩ := r
  obtain ⟨_,_,run⟩ := returned run
  cases repeated with
  | false => exact ih j _ _ _ _ rest tail later h _ run
  | true =>
    have direct : mode = .Direct ∨ mode = .DirectReceiver → ∀ {a back}, Facts.edit f id =
        .ok (a,back) → Pathed mode (back {a with direct := .Known id}) rest ∧
          Sound g s W (back {a with direct := .Known id}) := by
      intro fits a back edit
      have turn : Turned g W f id (back {a with direct := .Known id}) :=
        settled edit (here fits) ⟨rfl,rfl,rfl⟩ rfl
      suffices self : ∀ b, (back {a with direct := .Known id}).summaries.val[id.val]? = some b →
          b.direct = .Known id from
        ⟨fun b hit _ => (later b hit fits).turned turn self,h.stage.sound.turned turn (.inr self)⟩
      intro b read
      obtain ⟨old,eq⟩ := Lookup.Census.edited edit {a with direct := .Known id}
      rw [eq] at read
      dsimp only at read
      rw [RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).1] at read
      cases read
      rfl
    cases mode with
    | Target =>
      obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
      obtain ⟨_,wake,run⟩ := returned run
      obtain ⟨one,two⟩ := quiet ((Calm.refl f).edit edit {a with endpoint := .Refused} rfl)
      exact ih j _ _ _ _ rest tail one
        ⟨⟨two,h.stage.inferred,h.stage.rooted⟩,h.seats,h.queued.changed wake⟩ _ run
    | Surface =>
      obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
      obtain ⟨_,wake,run⟩ := returned run
      obtain ⟨one,two⟩ := quiet ((Calm.refl f).edit edit {a with surface := .Known id} rfl)
      exact ih j _ _ _ _ rest tail one
        ⟨⟨two,h.stage.inferred,h.stage.rooted⟩,h.seats,h.queued.changed wake⟩ _ run
    | Direct =>
      obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
      obtain ⟨_,wake,run⟩ := returned run
      obtain ⟨one,two⟩ := direct (.inl rfl) edit
      exact ih j _ _ _ _ rest tail one
        ⟨⟨two,h.stage.inferred,h.stage.rooted⟩,h.seats,h.queued.changed wake⟩ _ run
    | Receiver =>
      obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
      obtain ⟨y,step,run⟩ := returned run
      have calm : Calm f y := by
        split at step
        · obtain ⟨⟨b,again⟩,flag,step⟩ := returned step
          cases Result.ok_injective step
          exact ((Calm.refl f).edit edit {a with extent := .Endless} rfl).edit flag
            {b with returned := true} rfl
        cases Result.ok_injective step
        exact (Calm.refl f).edit edit {a with extent := .Endless} rfl
      obtain ⟨_,wake,run⟩ := returned run
      obtain ⟨one,two⟩ := quiet calm
      exact ih j _ _ _ _ rest tail one
        ⟨⟨two,h.stage.inferred,h.stage.rooted⟩,h.seats,h.queued.changed wake⟩ _ run
    | DirectReceiver =>
      cases member with
      | false => exact ih j _ _ _ _ rest tail later h _ run
      | true =>
        obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
        obtain ⟨_,wake,run⟩ := returned run
        obtain ⟨one,two⟩ := direct (.inr rfl) edit
        exact ih j _ _ _ _ rest tail one
          ⟨⟨two,h.stage.inferred,h.stage.rooted⟩,h.seats,h.queued.changed wake⟩ _ run

private theorem Live.visit {marks : Slice Colour} {mode : Path} {v} (h : Live g s W f q)
    (run : solve.visit g s f q marks i mode = .ok (x,w,v)) : Live g s W x w := by
  rw [solve.visit] at run
  obtain ⟨path,fresh,run⟩ := returned run
  obtain ⟨_,again,empty⟩ := RustM4.Stack.fresh (graph.Instance × Bool)
  cases Result.ok_injective (fresh.symm.trans again)
  obtain ⟨⟨_,_,_⟩,walk,run⟩ := returned run
  obtain ⟨qs,stack,good⟩ := walks g s f mode _ _ _ [] empty nofun _ walk
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact unwinds s _ _ f q _ mode qs stack good h (x,w,v) run

private theorem colours (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) (mode : Path) :
    ∀ it f q ms, Live g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W f q →
      Returns (fun p => Live g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W p.1 p.2)
        (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 f q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it f q ms, Live g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W f q →
      Returns (fun p => Live g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W p.1 p.2) (loop it f q ms))
  · frame_admissible
  intro loop ih it f q ms h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨flag,_,run⟩ := returned run
    cases flag with
    | false => exact ih j _ _ _ h _ run
    | true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
      exact ih j _ _ _ (h.visit step) _ run

/-- One pass over the cycles keeps the state. -/
theorem Live.cycles {mode : Path} (h : Live g s W f q)
    (run : solve.cycles g s f q mode = .ok (x,w)) : Live g s W x w := by
  rw [solve.cycles] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact colours g _ _ _ _ _ _ _ _ _ _ _ _ _ mode _ f q _ h (x,w) run

private theorem unresolved (run : unresolved_marker g s f i = .ok true) :
    ∃ a, f.summaries.val[i.val]? = some a ∧ a.complete = false := by
  unfold unresolved_marker at run
  obtain ⟨a,read,run⟩ := returned run
  refine ⟨a,summary_iff.mp read,?_⟩
  cases done : a.complete with
  | false => rfl
  | true => simp [done] at run

private theorem marks (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it l f q, Live g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W f q →
      Returns (fun p => Live g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W p.2.1 p.2.2)
        (Layers.keep_markers_loop it l g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 f q) := by
  apply Layers.keep_markers_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it l f q, Live g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W f q →
      Returns (fun p => Live g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ W p.2.1 p.2.2)
        (loop it l f q))
  · frame_admissible
  intro loop ih it l f q h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact h
  | some id =>
  obtain ⟨flag,test,run⟩ := returned run
  cases flag with
  | false => exact ih j l f q h _ run
  | true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
    obtain ⟨_,hold,run⟩ := returned run
    obtain ⟨_,wake,run⟩ := returned run
    cases Result.ok_injective hold
    obtain ⟨b,read,open_⟩ := unresolved test
    have turn := settled (g := g) (W := W) edit ⟨b,read,h.stage.sound.own id b read open_⟩
      (b := {a with link := .Calculation, endpoint := .Body id, surface := .Known id,
                    direct := .Known id, transparent := false, held_marker := true,
                    extent := .Ends}) ⟨rfl,rfl,rfl⟩ rfl
    refine ih j _ _ _ ⟨⟨h.stage.sound.turned turn (.inr ?_),h.stage.inferred,h.stage.rooted⟩,
      h.seats,h.queued.changed wake⟩ _ run
    intro c new
    obtain ⟨old,eq⟩ := Lookup.Census.edited edit
      {a with link := .Calculation, endpoint := .Body id, surface := .Known id,
              direct := .Known id, transparent := false, held_marker := true, extent := .Ends}
    rw [eq] at new
    dsimp only at new
    rw [RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).1] at new
    cases new
    rfl

/-- The pass over unresolved markers keeps the state. -/
theorem Live.markers {l l' : Layers} (h : Live g s W f q)
    (run : Layers.keep_markers l g s f q = .ok (l',x,w)) : Live g s W x w := by
  rw [Layers.keep_markers] at run
  obtain ⟨_,_,run⟩ := returned run
  exact marks g _ _ _ _ _ _ _ _ _ _ _ _ _ _ l f q h (l',x,w) run

end RustM4.Configured.SourceAnswering
