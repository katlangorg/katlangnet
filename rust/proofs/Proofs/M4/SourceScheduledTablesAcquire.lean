import Proofs.M4.ParserLedger
import Proofs.M4.SourceScheduledTablesLower
import Proofs.M4.SourceScheduledTablesPrelude

/-! Keep the member names through every import, cache hit and refusal.
A splice redirects at most the body field of one member. The recovery
slot adds nothing to either table. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2 Access.Placement.Pass Access.Root

section

variable {b : Nat}

private theorem aliases (target) : ∀ iter n targets, Words.Indexed n →
    Returns (fun p => Grown n p.1)
      (modules.acquire.Loader.new_loop0_loop0 iter n targets target) := by
  apply modules.acquire.Loader.new_loop0_loop0.fixpoint_induct target
    (motive := fun loop => ∀ iter n targets, Words.Indexed n →
      Returns (fun p => Grown n p.1) (loop iter n targets))
  · frame_admissible
  · intro loop ih iter n targets h out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact .refl h
    | some =>
      obtain ⟨⟨_,_⟩,spelling,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      have step := (interned h spelling).1
      exact step.trans (ih _ _ _ step.index _ run)

private theorem resources : ∀ iter g targets active cached, State b g →
    Builds b (modules.acquire.Loader.new_loop0 iter g targets active cached) := by
  apply modules.acquire.Loader.new_loop0.fixpoint_induct
    (motive := fun loop => ∀ iter g targets active cached, State b g →
      Builds b (loop iter g targets active cached))
  · frame_admissible
  · intro loop ih iter g targets active cached prior out run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none =>
      cases Result.ok_injective run
      exact prior
    | some p =>
      obtain ⟨_,_⟩ := p
      obtain ⟨⟨_,_⟩,canonical,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,others,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      have one := (interned prior.2.1 canonical).1
      have two := aliases _ _ _ _ one.index _ others
      exact ih _ _ _ _ _ (prior.names (one.trans two)) _ run

private theorem start (settings inputs) : ∀ g,
    State b g → Builds b (modules.acquire.Loader.new g settings inputs) := by
  intro g prior
  unfold modules.acquire.Loader.new
  repeat' first | name_call resources | name_step

private theorem splice {l arena request unit cached} (prior : State b arena) :
    Builds b (modules.acquire.cache.Loader.splice l arena request unit cached) := by
  rintro ⟨_,_⟩ run
  rw [modules.acquire.cache.Loader.splice] at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some s =>
    cases entry : s.root with
    | none => simp [entry] at run
    | some id =>
      simp only [entry] at run
      obtain ⟨⟨_,_,_⟩,replace,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      cases dest : request.literal.holder with
      | none =>
        rw [dest] at replace
        obtain ⟨⟨_,_⟩,_,replace⟩ := returned replace
        obtain ⟨⟨_,_⟩,_,replace⟩ := returned replace
        obtain ⟨_,_,replace⟩ := returned replace
        cases Result.ok_injective replace
        exact prior
      | some m =>
        have changeAt : core.slice.Slice.get_mut
            (core.slice.index.SliceIndexUsizeSlice graph.Property) arena.members.slice m =
            .ok (arena.members.val[m.val]?,arena.members.slice.set_opt m) := RustM3.update _ _
        cases seen : arena.members.val[m.val]? with
        | none =>
          simp [dest,lift,alloc.vec.Vec.deref_mut,changeAt,seen,RustM3.Slots.untouched] at replace
          obtain ⟨rfl,rfl,rfl⟩ := replace
          exact prior
        | some p =>
          simp [dest,lift,alloc.vec.Vec.deref_mut,changeAt,seen] at replace
          obtain ⟨rfl,rfl,rfl⟩ := replace
          refine ⟨prior.1,prior.2.1,?_,prior.2.2.2⟩
          intro q hit
          change q ∈ (RustM3.write arena.members m {p with body := id}).val at hit
          rw [RustM3.write_val] at hit
          rcases List.mem_or_eq_of_mem_set hit with old | rfl
          · exact prior.2.2.1 q old
          exact prior.2.2.1 p (List.mem_of_getElem? seen)

private theorem defer : ∀ l g clause load c,
    State b g → Builds b (modules.acquire.Loader.defer l g clause load c) := by
  intro l g clause load c prior
  unfold modules.acquire.Loader.defer
  repeat' name_step

private theorem request : ∀ l g notices load c,
    State b g → Builds b (modules.acquire.Loader.spelling l g notices load c) := by
  intro l g notices load c prior
  unfold modules.acquire.Loader.spelling
  repeat' first
    | name_call defer
    | (apply keep; rotate_left; port_arg; intro)
    | name_step

private theorem parsed : ∀ l g notices r unit room,
    State b g → Builds b (modules.acquire.Loader.parsed l g notices r unit room) := by
  intro l g notices r unit room prior
  unfold modules.acquire.Loader.parsed
  repeat' first
    | name_call append
    | (apply keep; rotate_left; port_arg; intro)
    | name_step

private theorem accepted : ∀ l g notices r room t,
    State b g → Builds b (modules.acquire.Loader.accept l g notices r room t) := by
  intro l g notices r room t prior
  unfold modules.acquire.Loader.accept
  repeat' first | name_call parsed | name_step

private theorem fetched : ∀ l g notices inputs r,
    State b g → Builds b (modules.acquire.Loader.fetch l g notices inputs r) := by
  intro l g notices inputs r prior
  unfold modules.acquire.Loader.fetch
  repeat' first | name_call accepted | name_step

private theorem cached : ∀ l g notices r unit,
    State b g → Builds b (modules.acquire.cache.Loader.hit l g notices r unit) := by
  intro l g notices r unit prior
  unfold modules.acquire.cache.Loader.hit
  repeat' first | name_call splice | name_step

private theorem visit : ∀ l g notices inputs c load,
    State b g → Builds b (modules.acquire.Loader.visit l g notices inputs c load) := by
  intro l g notices inputs c load prior
  unfold modules.acquire.Loader.visit
  repeat' first
    | name_call request
    | name_call fetched
    | name_call cached
    | name_step

private theorem completed : ∀ l g notices r unit before,
    State b g → Builds b (modules.acquire.cache.Loader.finish l g notices r unit before) := by
  intro l g notices r unit before prior
  unfold modules.acquire.cache.Loader.finish
  repeat' first | name_call splice | name_step

private theorem step : ∀ l g notices inputs task,
    State b g → Builds b (modules.acquire.Loader.step l g notices inputs task) := by
  intro l g notices inputs task prior
  unfold modules.acquire.Loader.step
  repeat' first | name_call visit | name_call completed | name_step

private theorem executeLoop (inputs) : ∀ l g notices,
    State b g → Builds b (modules.acquire.Loader.execute_loop l g notices inputs) := by
  apply modules.acquire.Loader.execute_loop.fixpoint_induct inputs
    (motive := fun loop => ∀ l g notices, State b g → Builds b (loop l g notices))
  · frame_admissible
  · intro loop ih l g notices prior
    dsimp only
    repeat' first | name_call ih | name_call step | name_step

private theorem execute : ∀ l g notices inputs,
    State b g → Builds b (modules.acquire.Loader.execute l g notices inputs) := by
  intro l g notices inputs prior
  unfold modules.acquire.Loader.execute
  repeat' first | name_call executeLoop | name_step

private theorem load : ∀ g root native settings inputs notices,
    State b g → Builds b (modules.acquire.load g root native settings inputs notices) := by
  intro g root native settings inputs notices prior
  unfold modules.acquire.load
  repeat' first | name_call start | name_call execute | name_step

end

/-- Every member of an acquired program has a name in its word table. No body
is an alias, and a clause family has no written output of its own. -/
theorem acquired_names {text d profile ops policy inputs l}
    (run : katlang_kernel.acquire text d profile ops policy inputs = .ok l) :
    (∀ p ∈ l.program.members.val, p.name.val < l.program.names.words.val.length) ∧
      ∀ a ∈ l.program.bodies.val, Direct a := by
  unfold katlang_kernel.acquire at run
  obtain ⟨g,fresh,run⟩ := returned run
  obtain ⟨⟨_,_⟩,translated,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,native,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,imports,run⟩ := returned run
  obtain ⟨⟨_,_⟩,recovery,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  have initial : State 0 g := by
    obtain ⟨_,same,index,_⟩ := Lowering.start
    cases Result.ok_injective (same.symm.trans fresh)
    refine ⟨Nat.zero_le _,index,?_,?_⟩
    · rw [List.length_eq_zero_iff.mp (ParserRoom.offsets fresh).members]
      simp
    rw [List.length_eq_zero_iff.mp (ParserRoom.offsets fresh).bodies]
    simp
  have source := append _ _ _ _ initial _ translated
  have joined := load _ _ _ _ _ _ (install _ _ source _ native) _ imports
  exact (slot (by nofun) joined _ recovery).2.2

end RustM4.Configured.SourceScheduledTables
