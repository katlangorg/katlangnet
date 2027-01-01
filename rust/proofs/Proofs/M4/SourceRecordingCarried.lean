import Proofs.M4.SourceRecordingGrounded
import Proofs.M4.SourceScheduledChecksMeasure
import Proofs.M4.SourceSettlingWalk

/-! Detection and rewriting together. What they put into the bodies leads to
loaded expressions, and the parameter lists of the bodies stay short. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Structural SourceAdmission.SourceBranches
open Access.Root
open SourceScheduledRewriting (Elections)

variable {S : graph.Node → Prop} {N : Nat} {O : Nat → Prop} {g h p : graph.Graph}
  {m u : overlay.Map} {n : graph.Node} {r : graph.Rows} {l : Loaded} {a b : Analysis}

/-- The places of all loaded expressions. -/
theorem Sited.extend (P : Sited S N O g m) (call : overlay.Map.extend m h = .ok u) :
    Sited S N O g u := by
  have walk : ∀ m, Sited S N O g m → Returns (fun q => Sited S N O g ⟨q.1,q.2⟩)
      (overlay.Map.extend_loop m h) := by
    apply overlay.Map.extend_loop.fixpoint_induct h
      (motive := fun loop => ∀ m, Sited S N O g m →
        Returns (fun q => Sited S N O g ⟨q.1,q.2⟩) (loop m))
    · frame_admissible
    intro loop ih m P q call
    dsimp only at call
    split at call
    · obtain ⟨m1,step,call⟩ := returned call
      exact ih m1 (P.associate step) q call
    · cases Result.ok_injective call
      exact P
  unfold overlay.Map.extend at call
  obtain ⟨⟨v,i⟩,loop,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  cases Result.ok_injective call
  exact walk m P _ loop

/-- Row list zero and pattern list zero of a loaded program are empty. -/
theorem loaded_empty (input : Schedule.Input l) :
    (∃ v, l.program.rows.val[(0#usize : Usize).val]? = some v ∧ v.val = []) ∧
      (∃ v, l.program.patterns.val[(0#usize : Usize).val]? = some v ∧ v.val = []) ∧
      ∀ x ∈ l.program.bodies.val, SourceScheduledTables.Direct x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,read,_,load,image,_⟩ := input
  obtain ⟨_,direct⟩ := SourceScheduledTables.acquired_names load
  have zero := image.reserved read ParserRoom.Meter.parser_storage
  obtain ⟨v,at_,flat⟩ := zero.signature
  refine ⟨zero.rows,⟨v,at_,?_⟩,direct⟩
  generalize v.val = xs at flat
  cases flat
  rfl

/-- The bodies after both passes. -/
structure Carried (S : graph.Node → Prop) (N : Nat) (g p : graph.Graph) : Prop where
  longer : Longer g p
  opens : ∀ (i : Nat) a b, g.bodies.val[i]? = some a → p.bodies.val[i]? = some b →
    Row S N Shut g a.opens → Row S N Shut p b.opens
  sound : ∀ (i : Nat) a b, g.bodies.val[i]? = some a → p.bodies.val[i]? = some b →
    Sound S N g a → Sound S N p b
  kinds : ∀ (i : Nat) a b, g.bodies.val[i]? = some a → p.bodies.val[i]? = some b →
    b.kind = a.kind ∨ ∃ n p q, b.kind = .Alias n p q
  lists : ∀ b ∈ p.bodies.val, ∃ v ys, p.patterns.val[b.parameters.val]? = some v ∧
    Patterns.Expansion p v.val ys ∧ ys.length ≤ 402653184

private theorem Fine.onto {S' : graph.Node → Prop} {N' : Nat} {t : graph.Term}
    (onto : ∀ n, Good S N Shut g n → Good S' N' Shut h n)
    (same : ∀ es, Ownership.children g t = some es → Ownership.children h t = some es)
    (fine : Fine S N Shut g t) : Fine S' N' Shut h t := by
  obtain ⟨_,es,parts,below⟩ := fine
  exact ⟨fun _ _ => not_false,es,same es parts,fun x hit => onto _ (below x hit)⟩

private theorem Row.onto {S' : graph.Node → Prop} {N' : Nat}
    (onto : ∀ n, Good S N Shut g n → Good S' N' Shut g n)
    (row : Row S N Shut g r) : Row S' N' Shut g r := by
  obtain ⟨_,v,read,good⟩ := row
  exact ⟨not_false,v,read,fun x hit => onto x (good x hit)⟩

private theorem Sound.onto {S' : graph.Node → Prop} {N' : Nat} {x : graph.Algorithm}
    (onto : ∀ n, Good S N Shut g n → Good S' N' Shut g n)
    (sound : Sound S N g x) : Sound S' N' g x :=
  ⟨sound.opens.onto onto,sound.output.onto onto,fun n p q eq => onto n (sound.target n p q eq)⟩

/-- Both passes of a resolution within its limits. -/
theorem Reached.carried {k m g t h c n e o} (short : Shortened) (elect : Elections)
    (R : Reached l a b k m g t h c n e o)
    (closed : ∀ n, S n → n.val < a.program.nodes.val.length ∧ ∃ e,
      a.program.nodes.val[n.val]? = some e ∧ Fine S a.program.nodes.val.length Shut a.program e.term)
    (low : ∀ l ∈ b.scopes.levels.val, ∀ n ∈ l.occurrences.val, n.val < a.program.nodes.val.length) :
    Carried S a.program.nodes.val.length a.program b.program := by
  obtain ⟨settled,x,extend,detect,_⟩ := R.stages.toMapped
  obtain ⟨input,⟨old,start⟩,_⟩ := settled
  have blank := SourceScheduledRewriting.blank_map input start
  obtain ⟨same,_⟩ := SourceScheduledSettlement.opened start
  obtain ⟨⟨v0,at0,empty0⟩,_⟩ := loaded_empty input
  rw [← same] at at0
  have zero : Row S a.program.nodes.val.length Shut a.program 0#usize :=
    ⟨not_false,v0,at0,by rw [empty0]; nofun⟩
  have P0 : Sited S a.program.nodes.val.length Shut a.program a.map := by
    refine ⟨le_rfl,nofun,closed,fun i p read => ?_⟩
    unfold overlay.Map.empty at blank
    obtain ⟨_,_,blank⟩ := returned blank
    rw [← Result.ok_injective blank] at read
    simp at read
  have first := detected_pass (P0.extend extend) zero low (detect R.fine)
  have program := R.more.program
  have G1 : Longer g h := by
    rw [program]
    exact ⟨List.prefix_rfl,List.prefix_rfl,fun _ _ _ read => read,le_rfl⟩
  have bodies : h.bodies = g.bodies := by rw [program]
  have P2 := first.placed.grow G1.any
  let S' : graph.Node → Prop := fun n =>
    n.val < h.nodes.val.length ∧ Good S a.program.nodes.val.length Shut h n
  have more : a.program.nodes.val.length ≤ h.nodes.val.length := P2.size
  have lift (n) (good : Good S a.program.nodes.val.length Shut h n) :
      Good S' h.nodes.val.length Shut h n := by
    obtain ⟨_,read,_⟩ := P2.parts good
    exact .old ⟨(List.getElem?_eq_some_iff.mp read).choose,good⟩
  have P3 : Sited S' h.nodes.val.length Shut h t := by
    refine ⟨le_rfl,nofun,fun n mem => ?_,fun n p read => ⟨fun mem => lift _ ?_,fun late =>
      (P2.outs n p read).2 (by omega)⟩⟩
    · obtain ⟨e,read,fine⟩ := P2.parts mem.2
      exact ⟨mem.1,e,read,fine.onto lift fun _ parts => parts⟩
    · cases good : mem.2 with
      | old mem => exact (P2.outs n p read).1 mem
      | new late => rw [(P2.outs n p read).2 late]; exact mem.2
  have second := applied_pass (Q := fun ps => c.finished = true ∧ ∃ x ∈ c.plans.val, x.parameters = ps)
    P3 ((zero.grow (first.longer.trans G1).any).onto lift)
    (fun done ask => (elect.elected _ _ _ _ _ _ _ _ _ _ _ R.stages.toChosen done ask).nodes)
    (fun done x hit => ⟨done,x,hit,rfl⟩) R.stages.rewrote
  have drop (n) (good : Good S' h.nodes.val.length Shut b.program n) :
      Good S a.program.nodes.val.length Shut b.program n := by
    induction good with
    | old mem => exact mem.2.grow second.longer.any
    | new late read plain shut parts _ ih => exact .new (by omega) read plain shut parts ih
  have middle {i : Nat} {z} (last : b.program.bodies.val[i]? = some z) :
      ∃ y, g.bodies.val[i]? = some y := by
    have size := R.done.stable.fixed.length
    rw [bodies] at size
    have low := (List.getElem?_eq_some_iff.mp last).choose
    exact ⟨_,List.getElem?_eq_getElem (by omega)⟩
  refine ⟨(first.longer.trans G1).trans second.longer,?_,?_,?_,?_⟩
  · intro i x z one two row
    obtain ⟨y,mid⟩ := middle two
    exact (second.opens i y z (bodies ▸ mid) two
      (((first.opens i x y one mid row).grow G1.any).onto lift)).onto drop
  · intro i x z one two fine
    obtain ⟨y,mid⟩ := middle two
    exact (second.sound i y z (bodies ▸ mid) two
      (((first.sound i x y one mid fine).grow G1).onto lift)).onto drop
  · intro i x z one two
    obtain ⟨y,mid⟩ := middle two
    rcases second.kinds i y z (bodies ▸ mid) two with eq | alias_
    · rw [eq]
      exact first.kinds i x y one mid
    · exact .inr alias_
  · intro z hit
    obtain ⟨i,two⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨y,mid⟩ := middle two
    obtain ⟨v,ys,read,flat,few⟩ := short _ _ _ _ _ _ _ _ _ _ _ R.stages.toChosen R.fine z.parameters (by
      rcases second.lists i y z (bodies ▸ mid) two with eq | planned
      · exact .inl ⟨y,List.mem_of_getElem? mid,eq.symm⟩
      · exact .inr planned)
    rw [← R.done.patterns] at read
    exact ⟨v,ys,read,SourceScheduledRewriting.expansion_same R.done.patterns flat,few⟩

end RustM4.Configured.SourceRecording
