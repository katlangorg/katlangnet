import Proofs.M4.SourceScheduledTablesNames

/-! Register the native names. Every operation and both Math spellings
are interned directly before their declarations. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2 Access.Placement.Pass Access.Root

variable {b : Nat}

private theorem last {g p} {c : Nat} (prior : State c g) (low : p.name.val < c) (le : b ≤ c) :
    Builds b (graph.Graph.declare g p) := by
  rintro ⟨m,u⟩ run
  exact (declare prior low (m,u) run).weaken le

private theorem signature (k x y z) : ∀ g, State b g → Builds b (prelude.signature g k x y z) := by
  intro g prior
  unfold prelude.signature
  repeat' first
    | (apply carry; apply slot; exact nofun; name_fact; port_arg; intro)
    | name_call addPatterns
    | (apply keep; rotate_left; port_arg; intro)
    | name_step

private theorem register (owner s k x y z) : ∀ g,
    State b g → Builds b (prelude.register g owner s k x y z) := by
  intro g prior
  unfold prelude.register prelude.member
  repeat' first
    | name_call signature
    | (apply last; name_fact; (dsimp only; omega); omega)
    | name_step

private theorem builtins (owner) : ∀ g, State b g → Builds b (prelude.builtins g owner) := by
  intro g prior
  unfold prelude.builtins
  repeat' first | name_call register | name_step

private theorem function (owner m s a x y) : ∀ g,
    State b g → Builds b (prelude.math g owner m s a x y) := by
  intro g prior
  unfold prelude.math prelude.member
  repeat' first | name_call signature | name_store | name_step

private theorem mathematics (owner m) : ∀ g,
    State b g → Builds b (prelude.mathematics g owner m) := by
  intro g prior
  unfold prelude.mathematics
  repeat' first | name_call function | name_step

private theorem parameters : ∀ iter n ps, Words.Indexed n →
    Returns (fun p => Grown n p.1) (prelude.operation_loop iter n ps) := by
  apply prelude.operation_loop.fixpoint_induct
    (motive := fun loop => ∀ iter n ps, Words.Indexed n →
      Returns (fun p => Grown n p.1) (loop iter n ps))
  · frame_admissible
  · intro loop ih iter n ps h out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact .refl h
    | some =>
      obtain ⟨⟨_,_⟩,spelling,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      have step := (interned h spelling).1
      exact step.trans (ih _ _ _ step.index _ run)

private theorem operation (owner op) : ∀ g,
    State b g → Builds b (prelude.operation g owner op) := by
  intro g prior out run
  unfold prelude.operation at run
  obtain ⟨⟨n,m⟩,spelling,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,args,run⟩ := returned run
  have named := prior.key (interned prior.2.1 spelling)
  have ready := named.names (parameters _ _ _ named.2.1 _ args)
  refine (?_ : Builds b _) _ run
  unfold prelude.member
  repeat' first
    | (apply carry; apply slot; exact nofun; name_fact; port_arg; intro)
    | name_call addPatterns
    | name_store
    | name_step

private theorem operations (owner) : ∀ iter g,
    State b g → Builds b (prelude.install_loop iter g owner) := by
  apply prelude.install_loop.fixpoint_induct owner
    (motive := fun loop => ∀ iter g, State b g → Builds b (loop iter g))
  · frame_admissible
  · intro loop ih iter g prior
    dsimp only
    repeat' first | name_call ih | name_call operation | name_step

theorem install (ops) : ∀ g, State b g → Builds b (prelude.install g ops) := by
  rintro g prior ⟨_,_⟩ call
  unfold prelude.install at call
  obtain ⟨⟨owner,_⟩,first,call⟩ := returned call
  obtain ⟨_,standard,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,directive,call⟩ := returned call
  obtain ⟨⟨_,_⟩,space,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,math,call⟩ := returned call
  obtain ⟨⟨_,_⟩,exported,call⟩ := returned call
  obtain ⟨_,functions,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,extra,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,two,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,three,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,four,call⟩ := returned call
  cases Result.ok_injective call
  have s1 := slot (by nofun) prior _ first
  have s2 := builtins _ _ s1 _ standard
  have s3 := register _ _ _ _ _ _ _ s2 _ directive
  have s4 := slot (by nofun) s3 _ space
  have named := s4.key (spelled s4.2.1 math)
  have s5 := last named (by dsimp only; omega) (Nat.le_max_left _ _) _ exported
  have s6 := mathematics _ _ _ s5 _ functions
  have s7 := operations _ _ _ s6 _ extra
  have w1 := (spelled s7.2.1 one).1
  have w2 := (spelled w1.index two).1
  have w3 := (spelled w2.index three).1
  have w4 := (spelled w3.index four).1
  exact s7.names (w1.trans (w2.trans (w3.trans w4)))

end RustM4.Configured.SourceScheduledTables
