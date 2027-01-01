import Proofs.M4.SourceSealingGrowth
import Proofs.M4.SourceSelectingBase

/-! Each inferred body of an order gets at most one equation, which starts with the list of that
body. This holds for every run that returns. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root RustM2

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {y z : signature.System}
  {m u : budget.Meter} {i : graph.Instance} {xs : List graph.Instance}

/-- The uses and the equations stay. -/
private def Noted (y z : signature.System) : Prop := z.uses = y.uses ∧ z.equations = y.equations

private theorem problem_noted (y) : ∀ it,
    Returns (fun x => Noted y x.2) (signature.equations.Ballot.problem_loop0 it y) := by
  apply signature.equations.Ballot.problem_loop0.fixpoint_induct y
    (motive := fun loop => ∀ it, Returns (fun x => Noted y x.2) (loop it))
  · frame_admissible
  · intro loop ih it v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    | some p =>
      obtain ⟨b,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact ⟨rfl,rfl⟩
      · dsimp only at run
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          cases Result.ok_injective run
          exact ⟨rfl,rfl⟩
        · exact ih _ v run

private theorem ballot_loop_grows (g) : ∀ it n out,
    Enlarges g (signature.equations.Ballot.result_loop it g n out) := by
  apply signature.equations.Ballot.result_loop.fixpoint_induct g
    (motive := fun loop => ∀ it n out, Enlarges g (loop it n out))
  · frame_admissible
  · intro loop ih it n out
    dsimp only
    repeat' first | apply ih | apply signature_grows | growth_step

private theorem family_ran {x : signature.Signature} (run : signature.equations.family g y i = .ok (x,h,z)) :
    Enlarged g h ∧ Noted y z := by
  unfold signature.equations.family signature.equations.Ballot.result at run
  obtain ⟨b,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨o,z1⟩,one,run⟩ := returned run
    unfold signature.equations.Ballot.problem at one
    obtain ⟨_,_,one⟩ := returned one
    obtain ⟨_,_,one⟩ := returned one
    have noted := problem_noted _ _ _ one
    cases o with
    | none =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨x1,h1⟩,two,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨ballot_loop_grows _ _ _ _ _ two,noted⟩
    | some _ => cases Result.ok_injective run; exact ⟨.refl g,noted⟩
  · cases Result.ok_injective run; exact ⟨.refl g,rfl,rfl⟩

/-- The equation `e` starts with the list of its own inferred body. -/
def Owning (g : graph.Graph) (e : signature.Equation) : Prop :=
  ∃ x, g.bodies.val[e.owner.val]? = some x ∧ x.kind = .Inferred ∧ e.own = x.parameters

/-- One body is registered. -/
private structure Added (g : graph.Graph) (y : signature.System) (i : graph.Instance) (z : signature.System)
    (h : graph.Graph) : Prop where
  uses : z.uses = y.uses
  grown : Enlarged g h
  made : z.equations = y.equations ∨ ∃ e, z.equations.val = y.equations.val ++ [e] ∧ e.owner = i ∧ Owning g e

private theorem register_ran (run : signature.equations.System.register y g f i = .ok (z,h)) : Added g y i z h := by
  unfold signature.equations.System.register at run
  obtain ⟨a,ask,run⟩ := returned run
  have read := (Admit.body_iff ..).mp ask
  obtain ⟨⟨z1,h1,x⟩,one,run⟩ := returned run
  have added : Added g y i z1 h1 := by
    clear run
    cases kind : a.kind with
    | Inferred =>
      rw [kind] at one
      obtain ⟨b,_,one⟩ := returned one
      obtain ⟨⟨z2,t⟩,two,one⟩ := returned one
      cases Result.ok_injective one
      split at two
      · cases Result.ok_injective two
        exact ⟨rfl,.refl g,.inl rfl⟩
      · obtain ⟨link,_,two⟩ := returned two
        obtain ⟨v,push,two⟩ := returned two
        cases Result.ok_injective two
        exact ⟨rfl,.refl g,.inr ⟨_,push_ran push,rfl,a,read,kind,rfl⟩⟩
    | Family =>
      rw [kind] at one
      obtain ⟨⟨x1,h2,z2⟩,two,one⟩ := returned one
      cases Result.ok_injective one
      obtain ⟨grown,uses,equations⟩ := family_ran two
      exact ⟨uses,grown,.inl equations⟩
    | _ =>
      rw [kind] at one
      cases Result.ok_injective one
      exact ⟨rfl,.refl g,.inl rfl⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o <;> cases Result.ok_injective run <;> exact ⟨added.uses,added.grown,added.made⟩

/-- The bodies `xs` are registered, each at most once. -/
structure Made (g : graph.Graph) (y : signature.System) (xs : List graph.Instance) (z : signature.System)
    (h : graph.Graph) : Prop where
  uses : z.uses = y.uses
  grown : Enlarged g h
  made : ∃ es, z.equations.val = y.equations.val ++ es ∧ (es.map fun e => e.owner).Sublist xs ∧
    ∀ e ∈ es, Owning g e

private theorem Made.after {y1 : signature.System} {g1 : graph.Graph} (a : Added g y i y1 g1)
    (b : Made g1 y1 xs z h) : Made g y (i::xs) z h := by
  obtain ⟨uses,grown,es,equations,owners,own⟩ := b
  have back : ∀ e, Owning g1 e → Owning g e := by
    rintro e ⟨x,read,rest⟩
    exact ⟨x,by rw [← a.grown.bodies]; exact read,rest⟩
  refine ⟨uses.trans a.uses,a.grown.trans grown,?_⟩
  rcases a.made with same | ⟨e,more,owner,mine⟩
  · exact ⟨es,by rw [equations,same],owners.cons i,fun e he => back e (own e he)⟩
  · refine ⟨e::es,by rw [equations,more]; simp,?_,?_⟩
    · rw [List.map_cons,owner]; exact owners.cons_cons i
    · rintro e' he
      rcases List.mem_cons.mp he with rfl | he
      · exact mine
      · exact back e' (own e' he)

private theorem declare_loop_ran (s : scope.Scopes) (f : «structure».Facts) : ∀ (xs : List graph.Instance)
    (it : core.slice.iter.Iter graph.Instance) (y : signature.System) (g : graph.Graph) (z : signature.System)
    (h : graph.Graph), Rest it xs → signature.equations.System.declare_loop1 it y g s.levels s.order s.earlier s.start
      s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f = .ok (z,h) →
    Made g y xs z h := by
  intro xs
  induction xs with
  | nil =>
    intro it y g z h rest run
    rw [signature.equations.System.declare_loop1.eq_def,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,.refl g,[],by simp,by simp,by simp⟩
  | cons i xs ih =>
    intro it y g z h rest run
    obtain ⟨j,next,tail⟩ := more rest
    rw [signature.equations.System.declare_loop1.eq_def,next,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨y1,g1⟩,one,run⟩ := returned run
    have added := register_ran one
    have onward : ∀ v, signature.equations.System.declare_loop1 j {y1 with units := v} g1 s.levels s.order s.earlier
        s.start s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f =
          .ok (z,h) → Made g y (i::xs) z h := by
      intro v run
      have made := ih j {y1 with units := v} g1 z h tail run
      exact .after added ⟨made.uses,made.grown,made.made⟩
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact onward y1.units run
    | some k =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨o,_⟩,_,run⟩ := returned run
      cases o with
      | none => exact onward _ run
      | some _ =>
        obtain ⟨_,_,run⟩ := returned run
        exact onward _ run

/-- **The registration.** Either the operation could not pay and nothing changed, or the bodies of
its order are registered. -/
theorem analyze_ran (run : signature.equations.System.analyze y g s f m = .ok (z,h,u)) :
    (z = y ∧ h = g) ∨ Made g y z.order.val z h := by
  unfold signature.equations.System.analyze at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨b,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨z1,h1⟩,one,run⟩ := returned run
      cases Result.ok_injective run
      refine .inr ?_
      unfold signature.equations.System.declare at one
      obtain ⟨_,_,one⟩ := returned one
      obtain ⟨_,_,one⟩ := returned one
      obtain ⟨_,_,one⟩ := returned one
      obtain ⟨order,_,one⟩ := returned one
      obtain ⟨it,start,one⟩ := returned one
      obtain ⟨⟨z2,h2⟩,two,one⟩ := returned one
      cases Result.ok_injective one
      have rest : Rest it order.val := by
        cases Result.ok_injective start
        simpa using rest_start (alloc.vec.Vec.deref order)
      have made := declare_loop_ran s f _ _ _ _ _ _ rest two
      exact ⟨made.uses,made.grown,made.made⟩
    · cases Result.ok_injective run
      exact .inl ⟨rfl,rfl⟩
  · cases Result.ok_injective run
    exact .inl ⟨rfl,rfl⟩

end RustM4.Configured.SourceSealing
