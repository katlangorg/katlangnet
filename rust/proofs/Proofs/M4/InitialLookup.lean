import Proofs.M4.AbsentStatic
import Proofs.M4.RootWork
import Proofs.M4.AcquiredRoot

/-! Initial lookup after both entry checks. On the route without
a module table only the aggregate stack and pattern budgets remain.
With a table the prefix bound must also cover pending regions. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

def ScopeRoom (l : Loaded) : Option modules.source.Inputs → Prop
  | none => Absent.ScopeSpace l.program
  | some _ => AllowsTraversal l

structure FirstLookup (l : Loaded) (s : scope.Scopes) : Prop where
  tables : Tables s
  directory : Directory l.program s
  owners : Completion.ScopeOrigins l.program l.prelude l.root s
  queries : Queries l.program s

theorem first_lookup {t cap profile ops policy inputs d l s}
    (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (source : Acquired t d profile ops inputs l)
    (checks : EntryChecks l policy inputs) (room : ScopeRoom l inputs)
    (built : scope.build l.program l.prelude l.root = .ok s) :
    FirstLookup l s := by
  cases inputs with
  | none =>
    obtain ⟨clear,clean⟩ := checks rfl
    obtain ⟨clock,why,ready⟩ := Absent.prepare read fit run
    have meter : clock.failure = none := (source_initial_stop ready.start).trans clear
    cases Result.ok_injective (ready.measured.symm.trans clean)
    obtain ⟨_,call,tables,dir,owners,queries,_⟩ :=
      Absent.indexed_from_graph read fit run ready (fun _ => room)
    have root : Absent.entry l clock none = l.root := by simp [Absent.entry,meter]
    rw [root] at call owners
    cases Result.ok_injective (call.symm.trans built)
    exact ⟨tables,dir,owners,queries⟩
  | some _ =>
    have safe := source.traversable read ParserRoom.Meter.parser_storage fit room
    obtain ⟨dir,owners,tables,size,_,rank⟩ := built_table safe built
    exact ⟨tables,dir,owners,fun _ inj mode i bound n =>
      resolved tables.binders tables.promotions tables.properties inj rank mode i (by rwa [size]) n⟩

def InitialEvidence (l : Loaded) : Prop :=
  ∀ s, scope.build l.program l.prelude l.root = .ok s → FirstLookup l s

end RustM4.Configured
