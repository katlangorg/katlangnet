import Proofs.M4.ParserLedger
import Proofs.M4.RootReturns

/-! Preflight publishes precisely the arena at the end of the parser
stack. A terminal parse can have live work on the stack, including
an unfinished group. Use the complete-file estimate only on the other
route, including the case where preflight itself refused the root. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 Access.Root
open parser parser.measure

private theorem notes : ∀ it p,
    Returns (fun q => q.tree = p.tree) (measure.Parser.preflight_loop0_loop0 it p) := by
  apply measure.Parser.preflight_loop0_loop0.fixpoint_induct
    (motive := fun loop => ∀ it (p : Parser), Returns (fun q => q.tree = p.tree) (loop it p))
  · frame_admissible
  intro loop ih it p q get
  dsimp only at get
  obtain ⟨⟨o,j⟩,_,get⟩ := returned get
  cases o with
  | none => cases Result.ok_injective get; rfl
  | some span =>
    obtain ⟨r,_,get⟩ := returned get
    exact ih j {p with input := r} q get

private theorem heights (p : Parser) : ∀ work,
    Returns (fun pair => pair.2.tree = p.tree) (measure.Parser.preflight_loop0 work p) := by
  apply measure.Parser.preflight_loop0.fixpoint_induct p
    (motive := fun loop => ∀ work, Returns (fun pair => pair.2.tree = p.tree) (loop work))
  · frame_admissible
  intro loop ih work pair get
  dsimp only at get
  obtain ⟨⟨o,v⟩,_,get⟩ := returned get
  cases o with
  | none =>
    obtain ⟨iter,_,get⟩ := returned get
    obtain ⟨q,run,get⟩ := returned get
    cases Result.ok_injective get
    exact notes iter p q run
  | some item =>
    obtain ⟨parent,part⟩ := item
    obtain ⟨path,_,get⟩ := returned get
    split at get
    · obtain ⟨_,_,get⟩ := returned get
      cases Result.ok_injective get
      rfl
    obtain ⟨_,_,get⟩ := returned get
    obtain ⟨next,_,get⟩ := returned get
    exact ih next pair get

theorem arena {m q : Parser} {t : Units} {d : raw.Document}
    (drive : Parser.drive m t = .ok q) (complete : Parser.complete m t 0#usize = .ok d) :
    d.tree = q.tree := by
  rw [Parser.complete,drive,bind_ok] at complete
  obtain ⟨r,_,complete⟩ := returned complete
  obtain ⟨⟨p,h⟩,run,complete⟩ := returned complete
  have same : p.tree = q.tree := by
    split at run
    · cases Result.ok_injective run; rfl
    obtain ⟨⟨i,u⟩,flight,run⟩ := returned run
    rw [measure.Parser.preflight] at flight
    obtain ⟨work,_,use⟩ := returned flight
    cases Result.ok_injective run
    exact heights {q with input := r} work _ use
  cases h <;> simp [core.option.Option.is_some] at complete <;> subst d <;> exact same

theorem clean_root {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0) :
    d.root.isSome = true := by
  by_cases ok : Accepts Grammar.language t profile
  · obtain ⟨_,again,root,_⟩ := (source_acceptance t cap profile).mp ok
    cases Result.ok_injective (again.symm.trans read)
    exact root
  obtain ⟨_,again,_,bad⟩ := source_rejection t cap profile ok
  cases Result.ok_injective (again.symm.trans read)
  omega

def TablesUsed (tree : raw.Tree) : Nat :=
  tree.nodes.val.length + tree.bundles.val.length + tree.links.val.length +
    tree.bodies.val.length + tree.patterns.val.length + tree.groups.val.length

theorem measured {w : Driver.SourceFile} {q p root} (done : Driver.CompleteFile w q p root) :
    TablesUsed q.tree ≤ 3221227244 := by
  have paid := done.work
  have start : Driver.bill w.initial {} = 4 := by
    conv => lhs;rw [w.start.allocated]
    simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
      Machine.extend,Machine.noneDeclared,Arena.addBody,Arena.list,Driver.bill]
  have high := done.active.top
  have size := w.start.short.trans w.start.bound
  unfold Driver.Paid at paid
  rw [start] at paid
  unfold TablesUsed
  unfold Driver.bill at paid
  omega

theorem receipt {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d) :
    ∃ w : Driver.SourceFile, ∃ q xs, w.text = t ∧ w.profile = profile ∧ w.cap = cap ∧
      Machine.Steps t w.initial [Machine.start] q xs ∧ d.tree = q.tree ∧
      d.numbers = w.initial.numbers ∧
      ((d.root = none ∧ 0 < d.diagnostics.errors.val ∧ q.input.stopped = true) ∨
       (xs = [] ∧ TablesUsed d.tree ≤ 3221227244 ∧ ∃ p root, Driver.CompleteFile w q p root)) := by
  obtain ⟨s,m,ds,start,boot⟩ := Grammar.beginFile le cap profile
  let w : Driver.SourceFile := ⟨t,cap,profile,s,m,ds,start⟩
  have complete := boot.symm.trans read
  obtain ⟨_,doc,finished,_,_,numbers,_⟩ := Driver.document w (program w)
  cases Result.ok_injective (complete.symm.trans finished)
  cases program w with
  | @halt q p xs r run _ bad _ =>
    obtain ⟨st,_,drive⟩ := run.stopped start.frames bad.dead
    have same := arena drive complete
    have none : d.root = none := by
      rw [Parser.complete,drive,bind_ok] at complete
      simp [bad.dead,core.option.Option.is_some] at complete
      subst d
      rfl
    have errors : 0 < d.diagnostics.errors.val := by
      by_contra small
      have root := clean_root read (by omega)
      simp [none] at root
    exact ⟨w,q,xs,rfl,rfl,rfl,run,same,numbers,.inl ⟨none,errors,bad.dead⟩⟩
  | @done q p root run _ done =>
    obtain ⟨st,_,drive⟩ := run.finished start.frames
    have same := arena drive complete
    change d.tree = q.tree at same
    have size := measured done
    exact ⟨w,q,[],rfl,rfl,rfl,run,same,numbers,
      .inr ⟨rfl,same.symm ▸ size,p,root,done⟩⟩

end RustM4.ParserRoom
