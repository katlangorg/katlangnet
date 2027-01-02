import Proofs.M4.SourceReplayingGroup
import Proofs.M4.SourceScheduledRewritingWalks

/-! Where a parameter stands. A walk also tells the place of each pattern, and a
place that a table remembers can be read again later. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g h : graph.Graph} {ns : List Nat} {x : signature.origins.Address} {p : graph.Pattern} {n : graph.Name}
  {ps : List graph.Pattern}

/-- The pattern at a place of a stored list. -/
def Stands (g : graph.Graph) (x : signature.origins.Address) (p : graph.Pattern) : Prop :=
  ∃ v, g.patterns.val[x.1.val]? = some v ∧ v.val[x.2.val]? = some p

/-- A parameter that may stand in a stored list. -/
def Leafy (ns : List Nat) (p : graph.Pattern) : Prop := (∃ b, p.kind = .Bind b) ∧ Listed ns [p]

/-- The place of a stored parameter with this name. -/
def Placed (g : graph.Graph) (n : graph.Name) (x : signature.origins.Address) : Prop :=
  ∃ p b, Stands g x p ∧ p.kind = .Bind b ∧ b.name = n

theorem Stands.adds (e : Stands g x p) (a : Adds g h) : Stands h x p := by
  obtain ⟨v,read,here⟩ := e
  exact ⟨v,a.kept read,here⟩

theorem Placed.adds (e : Placed g n x) (a : Adds g h) : Placed h n x := by
  obtain ⟨p,b,here,kind,word⟩ := e
  exact ⟨p,b,here.adds a,kind,word⟩

/-- A stored pattern has a listed word and place. -/
theorem Stands.listed (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (e : Stands g x p) : Listed ns [p] := by
  obtain ⟨v,read,here⟩ := e
  intro q mem
  rw [List.mem_singleton] at mem
  exact mem ▸ names v (List.mem_of_getElem? read) p (List.mem_of_getElem? here)

/-- Another capture with the same name and written place may stand there too. -/
theorem Leafy.same {q : graph.Pattern} {b c : graph.Capture} (e : Leafy ns p) (one : p.kind = .Bind b) (two : q.kind = .Bind c)
    (word : c.name = b.name) (place : q.written = p.written) : Leafy ns q := by
  refine ⟨⟨c,two⟩,fun r mem => ?_⟩
  rw [List.mem_singleton] at mem
  subst mem
  have old := e.2 p List.mem_cons_self
  refine ⟨fun x eq => old.1 x ?_,place ▸ old.2⟩
  simp only [spelled,two,Option.some.injEq] at eq
  simp [spelled,one,←eq,word]

private theorem items_read {s : Slice graph.Pattern} {l : graph.Patterns} (run : graph.Graph.items g l = .ok s) :
    ∃ v, g.patterns.val[l.val]? = some v ∧ v.val = s.val := by
  unfold graph.Graph.items at run
  simp only [deref_val,fetch,bind_ok] at run
  cases hit : g.patterns.val[l.val]? with
  | none => rw [hit] at run; simp at run
  | some v =>
    rw [hit] at run
    cases Result.ok_injective run
    exact ⟨v,rfl,(Slice.from_val _ _).symm⟩

private theorem place_loop : ∀ (fs : List Patterns.Frame) (c : walk.PatternWalk)
    (o : Option (graph.Patterns × Usize × graph.Pattern)) (w : walk.Pending (graph.Patterns × Usize)),
    RustM4.Stack c.work fs → walk.PatternWalk.located_loop c g = .ok (o,w) →
      ∀ a i p, o = some (a,i,p) → Stands g (a,i) p := by
  intro fs
  induction fs with
  | nil =>
    intro c o w stack run a i p here
    rw [walk.PatternWalk.located_loop.eq_def,RustM4.Stack.nil stack,bind_ok] at run
    have same := Result.ok_injective run
    rw [Prod.mk.injEq] at same
    rw [← same.1] at here
    cases here
  | cons f fs ih =>
    intro c o w stack run a i p here
    obtain ⟨id,j⟩ := f
    obtain ⟨u,pop,prev⟩ := RustM4.Stack.pop stack
    rw [walk.PatternWalk.located_loop.eq_def,pop,bind_ok] at run
    obtain ⟨s,got,run⟩ := returned run
    obtain ⟨v,read,same⟩ := items_read got
    simp only [fetch,bind_ok] at run
    cases hit : s.val[j.val]? with
    | none =>
      rw [hit] at run
      exact ih ⟨u⟩ o w prev run a i p here
    | some q =>
      rw [hit] at run
      simp only [lift,bind_ok] at run
      obtain ⟨p3,_,run⟩ := returned run
      have out : o = some (id,j,q) := by
        cases kind : q.kind <;> rw [kind] at run <;> simp only at run
        all_goals first
          | (have eq := Result.ok_injective run
             rw [Prod.mk.injEq] at eq
             exact eq.1.symm)
          | (obtain ⟨p4,_,run⟩ := returned run
             have eq := Result.ok_injective run
             rw [Prod.mk.injEq] at eq
             exact eq.1.symm)
      rw [out] at here
      simp only [Option.some.injEq,Prod.mk.injEq] at here
      obtain ⟨rfl,rfl,rfl⟩ := here
      exact ⟨v,read,by rw [same]; exact hit⟩

/-- A walk also tells where each pattern stands. -/
theorem located_at {c : walk.PatternWalk} (ready : Patterns.Ready g c ps) :
    walk.PatternWalk.located c g ⦃ o d => o.map (fun t => t.2.2) = ps.head? ∧ Patterns.Ready g d ps.tail ∧
      ∀ a i p, o = some (a,i,p) → Stands g (a,i) p ⦄ := by
  obtain ⟨⟨o,d⟩,run,first,rest⟩ := finishes (located_runs ready)
  refine returns run ⟨first,rest,?_⟩
  obtain ⟨fs,stack,_⟩ := ready
  unfold walk.PatternWalk.located at run
  obtain ⟨⟨o1,w⟩,run1,eq⟩ := returned run
  simp only [uncurry_apply_pair] at eq
  have same := Result.ok_injective eq
  rw [Prod.mk.injEq] at same
  intro a i p here
  exact place_loop fs c o1 w stack run1 a i p (same.1.trans here)

/-- Reading the place of a parameter gives it back. A new one gets the record of its place. -/
theorem address_runs (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (here : Placed g n x) :
    katlang_kernel.signature.origins.Address.read x g ⦃ p => Leafy ns p ⦄ := by
  obtain ⟨p,b,stands,kind,_⟩ := here
  have listed := stands.listed names
  obtain ⟨v,read,here⟩ := stands
  obtain ⟨a,i⟩ := x
  simp only at read here
  have leaf : Leafy ns p := ⟨⟨b,kind⟩,listed⟩
  unfold katlang_kernel.signature.origins.Address.read
  step with items_low (List.getElem?_eq_some_iff.mp read).1 as ⟨s,w,found,eq⟩
  cases Option.some.inj (read.symm.trans found)
  simp only [fetch,eq,here,bind_ok,kind]
  cases b.record <;> simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false]
  case New => exact returns rfl (leaf.same kind rfl rfl rfl)
  all_goals exact returns rfl leaf

end RustM4.Configured.SourceRooting
