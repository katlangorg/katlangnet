import Proofs.M4.SourceSheetProgramsScene
import Relations.M4.ContextCost
import Proofs.M4.HostField

/-! Admission rules on the two algorithms of a worksheet. A list of
plain binders with different names and at most one collector breaks no
rule of a head, and a single output row breaks no rule of a body. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Structural

/-- A list of plain binders that obeys the rules of one head. -/
structure Modest (ps : List graph.Pattern) : Prop where
  binds : ∀ p ∈ ps, ∃ b, p.kind = .Bind b ∧ b.mode ≠ .Meta
  few : ((ps.filterMap HeadRules.capture).filter fun b => HeadRules.collects b.mode).length ≤ 1
  names : ((ps.filterMap HeadRules.capture).map (·.name)).Nodup

theorem Modest.nil : Modest [] := ⟨by simp,by simp,by simp⟩

private def forest (ps : List graph.Pattern) : List HeadRules.Item := ps.map fun p => ⟨true,p,[]⟩

private theorem unfolds {g ps xs} (binds : ∀ p ∈ ps, ∃ b, p.kind = .Bind b ∧ b.mode ≠ .Meta)
    (x : HeadRules.Unfold g true ps xs) : xs = forest ps := by
  generalize eq : true = o at x
  induction x with
  | nil => rfl
  | @cons o p ps inner below rest read low _ _ ih =>
    subst eq
    obtain ⟨b,kind,_⟩ := binds p (List.mem_cons_self ..)
    have none_ : Patterns.child p = none := by simp [Patterns.child,kind]
    rw [none_] at read
    change inner = [] at read
    subst read
    cases low
    simp [forest,ih (fun q h => binds q (List.mem_cons_of_mem _ h)) rfl]

private theorem no_clash {test} : ∀ (bs prior : List graph.Capture),
    ((prior ++ bs).map (·.name)).Nodup → HeadRules.clash test prior bs = none := by
  intro bs
  induction bs with
  | nil => intro _ _; rfl
  | cons b bs ih =>
    intro prior once
    have fresh : HeadRules.earliest prior b.name = none := by
      refine List.find?_eq_none.mpr fun a mem => ?_
      rw [List.map_append,List.nodup_append] at once
      simpa using once.2.2 _ (List.mem_map.mpr ⟨a,mem,rfl⟩) _ (List.mem_cons_self ..)
    have later := ih (prior ++ [b]) (by simpa using once)
    simp [HeadRules.clash,HeadRules.fires,fresh,later]

theorem Modest.quiet {g ps xs w} (m : Modest ps) (x : HeadRules.Unfold g true ps xs) :
    HostRules.ordinary w ps xs 1 = none := by
  obtain rfl := unfolds m.binds x
  have shut : ∀ f : HeadRules.Item → Bool, (∀ p ∈ ps, f ⟨true,p,[]⟩ = false) →
      (forest ps).any f = false := by
    intro f each
    refine List.any_eq_false.mpr fun y hit => ?_
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hit
    simp [each p mem]
  have caps : HeadRules.captures (forest ps) = ps.filterMap HeadRules.capture := by
    simp [HeadRules.captures,forest,List.filterMap_map]
  have first : (forest ps).any (fun x => HeadRules.literal x.pattern) = false :=
    shut _ fun p hit => by
      obtain ⟨b,kind,_⟩ := m.binds p hit
      simp [HeadRules.literal,kind]
  have second : (forest ps).any HeadRules.lone = false := shut _ fun p hit => by
    obtain ⟨b,kind,_⟩ := m.binds p hit
    simp [HeadRules.lone,HeadRules.sequence,kind]
  have third : HeadRules.crowded ps (forest ps) = none := by
    unfold HeadRules.crowded
    have quiet : (ps :: (forest ps).map (·.level)).findSome? HeadRules.pair = none := by
      refine List.findSome?_eq_none_iff.mpr fun l hit => ?_
      rcases List.mem_cons.mp hit with rfl|later
      · have few := m.few
        unfold HeadRules.pair
        revert few
        generalize (l.filterMap HeadRules.capture).filter (fun b => HeadRules.collects b.mode) = bs
        intro few
        match bs, few with
        | [],_ => rfl
        | [_],_ => rfl
        | _::_::_,h => simp at h
      · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp later
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
        rfl
    rw [quiet]
    rfl
  have fourth : HeadRules.clash HeadRules.collects [] (HeadRules.captures (forest ps)) = none := by
    rw [caps]
    exact no_clash _ [] (by simpa using m.names)
  have fifth : HeadRules.misplaced (forest ps) = false := by
    unfold HeadRules.misplaced
    rw [caps,no_clash _ [] (by simpa using m.names),shut _ (by simp)]
    rfl
  unfold HostRules.ordinary
  rw [first,second,third,fourth,fifth]
  simp

/-- An algorithm with one row and a modest head breaks no rule. -/
structure Sober (g : graph.Graph) (i : graph.Instance) : Prop where
  parts : ∃ a ps row, g.bodies.val[i.val]? = some a ∧ (a.kind = .Inferred ∨ a.kind = .Written) ∧
    a.arms.val.length ≤ 1 ∧ a.properties.val.length ≤ 1 ∧
    g.patterns.val[a.parameters.val]? = some ps ∧ Modest ps.val ∧ Bundle g a.output [row]

variable {g : graph.Graph} {i : graph.Instance}

theorem Sober.target (x : Sober g i) : HostRules.target g i = none := by
  obtain ⟨a,_,_,read,kind,_⟩ := x.parts
  unfold HostRules.target HostRules.body
  rw [read]
  rcases kind with kind|kind <;> simp [kind]

theorem Sober.arms (x : Sober g i) : HostRules.armWork g (.Body i) ≤ 1 := by
  obtain ⟨a,_,_,read,_,few,_⟩ := x.parts
  simpa [HostRules.armWork,HostRules.body,read] using few

theorem Sober.quiet (x : Sober g i) {keep p n out} (b : HostRules.Breaks g keep i p n out) :
    out = none := by
  have target := x.target
  obtain ⟨a,ps,row,read,kind,_,_,params,modest,v,out_,one⟩ := x.parts
  cases b with
  | ordinary body _ head unfold_ rows =>
    cases Option.some.inj (read.symm.trans body)
    cases Option.some.inj (params.symm.trans head)
    cases Option.some.inj (out_.symm.trans rows)
    rw [one]
    exact modest.quiet unfold_
  | family body sort _ =>
    cases Option.some.inj (read.symm.trans body)
    rcases kind with kind|kind <;> rw [kind] at sort <;> cases sort
  | native _ _ => rfl
  | shape hit _ _ => rw [target] at hit; cases hit
  | chain hit _ _ _ => rw [target] at hit; cases hit

end RustM4.Sheet.SourceSheetPrograms
